import Paper0.CurvatureProfile
import Paper0.IntegratedDraws
import Paper0.ProfileCLT

/-! The residual scale in the covariance example. For m pair-specific
omitted coefficients, the mean square of the cross term divided by 3m
is exactly the omitted variance divided by 3m for unit observation errors. -/
open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal
namespace P0.CurvatureEnergy
open ResidualProcesses GeneralProjection StochasticBounds CurvatureProfile ProfileValidity
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

theorem omitted (P : Measure Ω) [IsProbabilityMeasure P] (b : (m : ℕ) → Fin m → Ω → ℝ)
    (ind : ∀ m, iIndepFun (b m) P)
    (τ C : ℝ) (var : ∀ m i, ∫ z, (b m i z)^2 ∂P=τ) (four : ∀ m i, MemLp (fun z ↦ (b m i z)^2) 2 P)
    (bound : ∀ m i, ∫ z, (b m i z)^4 ∂P≤C) :
    Small (fun _ ↦ P) (fun m z ↦ (∑ p : Fin m × Fin 3, (b m p.1 z*q p.2)^2)/(3*m)-τ) := by
  let S (m : ℕ) := (m:ℝ)⁻¹ • ∑ g, (fun z ↦ (b m g z)^2)
  have mem m : MemLp (S m) 2 P := by
    have eq : (∑ g : Fin m, (fun z ↦ (b m g z)^2))=fun z ↦ ∑ g, (b m g z)^2 := by ext; simp
    unfold S; rw [eq]; exact (memLp_finsetSum univ (fun g _ ↦ four m g)).const_smul _
  have ev (m : ℕ) (hm : 0 < m) : (∫ z,S m z ∂P)=τ := by
    simp only [S,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,integral_const_mul]
    rw [integral_finsetSum _ (fun g _ ↦ (four m g).integrable (by norm_num))]
    simp [var,show (m:ℝ)≠0 by exact_mod_cast hm.ne']
  have vv m : Var[S m;P]≤C/m := by
    have ii : iIndepFun (fun g (z : Ω) ↦ (b m g z)^2) P := (ind m).comp (fun _ x ↦ x^2) (fun _ ↦ measurable_id.pow_const 2)
    change Var[fun z ↦ (m:ℝ)⁻¹*(∑ g, (fun z ↦ (b m g z)^2)) z;P]≤_
    rw [variance_const_mul,IndepFun.variance_sum (fun g _ ↦ four m g) (fun _ _ _ _ hij ↦ ii.indepFun hij)]
    have le g : Var[fun z ↦ (b m g z)^2;P]≤C := (variance_le_expectation_sq (four m g).aestronglyMeasurable).trans (by simpa only [Pi.pow_apply,←pow_mul] using bound m g)
    calc _ ≤ (m:ℝ)⁻¹^2*(∑ _ : Fin m,C) := mul_le_mul_of_nonneg_left (sum_le_sum (fun g _ ↦ le g)) (sq_nonneg _)
         _ = _ := by by_cases h : (m:ℝ)=0 <;> simp [h] <;> field_simp
  have sm := ProfileCLT.variance_consistent S mem _ vv (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  intro ε hp; apply (sm ε hp).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [ev m hm]; congr 1; ext z
  simp only [Set.mem_ofPred_eq,S,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  change (ε < ‖(m:ℝ)⁻¹*(∑ i, (b m i z)^2)-τ‖) ↔ (ε < ‖(∑ p : Fin m × Fin 3, (b m p.1 z*q p.2)^2)/(3*m)-τ‖)
  rw [energy (fun g ↦ b m g z)]
  have eq : (3*(∑ g, (b m g z)^2))/(3*m)=(m:ℝ)⁻¹*(∑ g, (b m g z)^2) := by ring
  rw [eq]

theorem cross {m : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure A) [IsProbabilityMeasure Q]
    (b : Fin m → Ω → ℝ) (mb : ∀ g, Measurable (b g)) (ib : ∀ g, Integrable (fun z ↦ (b g z)^2) P)
    (τ : ℝ) (var : ∀ g, ∫ z, (b g z)^2 ∂P=τ)
    (e : A → (Fin m × Fin 3) → ℝ) (me : Measurable e) (lp : ∀ i, MemLp (fun a ↦ e a i) 2 Q)
    (iso : ∀ i j, (∫ a,e a i*e a j ∂Q)=if i=j then 1 else 0) :
    let v := fun z (p : Fin m × Fin 3) ↦ b p.1 z*q p.2
    (∫ u, ((v u.1 ⬝ᵥ e u.2)/(3*m))^2 ∂P.prod Q)=τ/(3*m) := by
  intro v
  let F := fun u : Ω × A ↦ (v u.1 ⬝ᵥ e u.2)^2
  have mF : Measurable F := by unfold F v dotProduct; fun_prop
  have ev z : (∫ a, F (z,a) ∂Q) = 3*∑ g, (b g z)^2 := by
    exact (ReferenceMoments.isotropic_contrast e lp iso (v z)).trans (energy (fun g ↦ b g z))
  have int : Integrable F (P.prod Q) := by
    apply (integrable_prod_iff mF.aestronglyMeasurable).mpr
    constructor
    · apply ae_of_all; intro z
      exact (memLp_finsetSum univ (fun i _ ↦ (lp i).const_mul (v z i))).integrable_sq
    · simp only [Real.norm_eq_abs,show ∀ z a, |F (z,a)|=F (z,a) from fun z a ↦ abs_of_nonneg (sq_nonneg _),ev]
      exact (integrable_finsetSum _ (fun g _ ↦ ib g)).const_mul _
  simp only [div_pow]
  rw [integral_div,show (∫ u, (v u.1 ⬝ᵥ e u.2)^2 ∂P.prod Q)=∫ u,F u ∂P.prod Q by rfl,
    integral_prod F int]
  simp_rw [ev]; rw [integral_const_mul,integral_finsetSum _ (fun g _ ↦ ib g)]
  simp only [var,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases h : (m:ℝ)=0
  · simp [h]
  · field_simp [h] <;> ring
end P0.CurvatureEnergy
