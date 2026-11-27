import Paper0.GaussianBlockMoments

/-! Exact variance of a Gaussian quadratic form, including the factor two
in the supplement's bound for the residual direction. -/
open MeasureTheory ProbabilityTheory Matrix Finset
namespace P0.GaussianQuadraticVariance
open ResidualProcesses NonGaussianCLT RandomLMMKernels ProjectedMoments GaussianMatrixLaws
open BlockKernelEnergy
variable {N : ℕ}
private noncomputable abbrev G (N : ℕ) := standardNormalLaw (Fin N)
private def coord (i : Fin N) (z : Fin N → ℝ) := z i

theorem fourth (i : Fin N) : Integrable (fun z : Fin N → ℝ ↦ z i^4) (G N) := by
  simpa only [← pow_mul] using (gaussian_square_memLp _ (standard_normal_coordinate_law i).hasGaussianLaw).integrable_sq

theorem mean (H : Matrix (Fin N) (Fin N) ℝ) :
    (∫ z, z ⬝ᵥ (H *ᵥ z) ∂G N)=H.trace := by
  let X (i j : Fin N) (z : Fin N → ℝ) := H i j * (z i*z j)
  have eq z : z ⬝ᵥ (H *ᵥ z)=∑ i, ∑ j, X i j z := by
    simp only [mulVec,dotProduct,mul_sum]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; unfold X; ring
  have integ i j : Integrable (X i j) (G N) :=
    ((standard_normal_coordinate_law i).hasGaussianLaw.memLp_two.integrable_mul
      (standard_normal_coordinate_law j).hasGaussianLaw.memLp_two).const_mul _
  simp_rw [eq]; rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ integ i j))]
  unfold Matrix.trace; apply sum_congr rfl; intro i _; rw [integral_finsetSum _ (fun j _ ↦ integ i j)]
  simp [X,integral_const_mul,SphericalLeverage.normal_iso,G,Matrix.diag]

theorem memLp (H : Matrix (Fin N) (Fin N) ℝ) : MemLp (fun z ↦ z ⬝ᵥ (H *ᵥ z)) 2 (G N) := by
  have eq (z : Fin N → ℝ) : z ⬝ᵥ (H *ᵥ z)=∑ i, ∑ j, z i*H i j*z j := by simp only [mulVec,dotProduct,mul_sum,mul_assoc]
  have e := energy_quad_sq_integrable (P:=G N) (X:=coord) 1 (fun i ↦ measurable_pi_apply i) fourth H
  have l : MemLp (fun z ↦ z ⬝ᵥ (H *ᵥ z)-H.trace) 2 (G N) := by
    apply (memLp_two_iff_integrable_sq (by simp_rw [eq]; fun_prop)).mpr
    simpa only [eq,coord,one_mul] using e
  apply (l.add (memLp_const (μ:=G N) H.trace)).ae_eq
  exact ae_of_all _ (fun z ↦ sub_add_cancel _ _)

private noncomputable abbrev Z (i j : Fin N) := energyCentredProduct 1 coord i j

theorem cross (p q : Fin N × Fin N) :
    (∫ z, Z p.1 p.2 z * Z q.1 q.2 z ∂G N) =
      (if q=p then (1:ℝ) else 0)+(if q=p.swap then 1 else 0) := by
  have m i : (∫ z, coord i z ∂G N)=0 := by unfold coord G; rw [(standard_normal_coordinate_law i).integral_eq]; simp
  have v i : (∫ z, coord i z^2 ∂G N)=1 := normal_square_mean _ (standard_normal_coordinate_law i)
  have diag (i : Fin N) : (∫ z, Z i i z * Z i i z ∂G N)=2 := by
    have lp := (standard_normal_coordinate_law i).hasGaussianLaw.memLp_two
    have eq (z : Fin N → ℝ) : Z i i z * Z i i z = z i^4-2*z i^2+1 := by simp only [Z,energyCentredProduct,coord,ite_true]; ring
    have hsub : Integrable (fun z : Fin N → ℝ ↦ z i^4-2*z i^2) (G N) := (fourth i).sub (lp.integrable_sq.const_mul 2)
    have two : (∫ z : Fin N → ℝ, z i^2 ∂G N)=1 := v i
    simp_rw [eq]; rw [integral_add hsub (integrable_const (1:ℝ)),
      integral_sub (fourth i) (lp.integrable_sq.const_mul 2),integral_const_mul,two]
    have h := (standard_normal_coordinate_law i).integral_comp (show AEStronglyMeasurable (fun y : ℝ ↦ y^4) _ by fun_prop)
    change (∫ z : Fin N → ℝ, z i^4 ∂G N)=_ at h
    rw [h,TildeBL.fourth_moment]; norm_num
  have off (i j : Fin N) (ne : i≠j) : (∫ z, Z i j z*Z i j z ∂G N)=1 := by
    have eq (z : Fin N → ℝ) : Z i j z*Z i j z=(coord i z)^2*(coord j z)^2 := by simp only [Z,energyCentredProduct,ite_eq_right ne,sub_zero]; ring
    simp_rw [eq]
    have hi := ((standard_normal_independent (Fin N)).indepFun ne).comp
      (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    change IndepFun (fun z ↦ coord i z^2) (fun z ↦ coord j z^2) (G N) at hi
    rw [hi.integral_fun_mul_eq_mul_integral ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable
      ((measurable_pi_apply j).pow_const 2).aestronglyMeasurable,v i,v j,one_mul]
  rcases p with ⟨i,j⟩; rcases q with ⟨k,l⟩
  by_cases a : (k,l)=(i,j)
  · cases a; simp only [ite_true,Prod.swap_prod_mk,Prod.mk.injEq]
    by_cases b : i=j
    · subst j; norm_num; exact diag i
    · simpa [b] using off i j b
  by_cases b : (k,l)=(j,i)
  · cases b
    have ne : i≠j := by rintro rfl; exact a rfl
    have symm : Z j i=Z i j := by funext z; simp [Z,energyCentredProduct,ne,ne.symm,mul_comm]
    rw [symm,off i j ne]; simp [a]
  rw [energy_cross_vanish (P:=G N) (X:=coord) 1 (fun i ↦ measurable_pi_apply i)
    (standard_normal_independent _) fourth m v i j k l (fun h ↦ a (Prod.ext h.1 h.2)) (fun h ↦ b (Prod.ext h.1 h.2))]
  simp [a,b]

/-- For symmetric H the two surviving contractions each give the squared
Frobenius norm. For arbitrary H the exact expression is Σ Hᵢⱼ² + HᵢⱼHⱼᵢ. -/
theorem exact_variance (H : Matrix (Fin N) (Fin N) ℝ) :
    Var[fun z ↦ z ⬝ᵥ (H *ᵥ z);G N] = ∑ i, ∑ j, ((H i j)^2+H i j*H j i) := by
  let a (p : Fin N × Fin N) := H p.1 p.2
  let f (p q : Fin N × Fin N) (z : Fin N → ℝ) := (a p*a q)*(Z p.1 p.2 z*Z q.1 q.2 z)
  have h2 i j := energy_cprod_memLp (P:=G N) (X:=coord) 1 (fun i ↦ measurable_pi_apply i) fourth i j
  have hi p q : Integrable (f p q) (G N) := ((h2 p.1 p.2).integrable_mul (h2 q.1 q.2)).const_mul _
  have eq (z : Fin N → ℝ) : (z ⬝ᵥ (H *ᵥ z)-H.trace)^2 = ∑ p, ∑ q, f p q z := by
    have e := energy_quad_decomp (X:=coord) 1 H z
    simp only [one_mul,coord] at e
    rw [show z ⬝ᵥ (H *ᵥ z)=∑ i,∑ j,z i*H i j*z j by simp only [mulVec,dotProduct,mul_sum,mul_assoc],e,sq,Finset.sum_mul_sum]
    apply sum_congr rfl; intro p _; apply sum_congr rfl; intro q _; unfold f a Z; ring
  rw [variance_eq_integral (memLp H).aemeasurable,mean]
  simp_rw [eq]; rw [integral_finsetSum _ (fun p _ ↦ integrable_finsetSum _ (fun q _ ↦ hi p q))]
  have per p : (∫ z, ∑ q, f p q z ∂G N) = (a p)^2+a p*a p.swap := by
    rw [integral_finsetSum _ (fun q _ ↦ hi p q)]
    simp only [f,integral_const_mul,cross,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,
      sum_ite_eq',mem_univ,ite_true,sq]
  simp_rw [per]; rw [Fintype.sum_prod_type]; rfl

theorem symmetric_variance (H : Matrix (Fin N) (Fin N) ℝ) (sym : H.transpose=H) :
    Var[fun z ↦ z ⬝ᵥ (H *ᵥ z);G N]=2*energy H := by
  rw [exact_variance,energy,mul_sum]; apply sum_congr rfl; intro i _; rw [mul_sum]
  apply sum_congr rfl; intro j _; have e := congrFun (congrFun sym i) j
  change H j i=H i j at e; rw [e]; ring

end P0.GaussianQuadraticVariance
