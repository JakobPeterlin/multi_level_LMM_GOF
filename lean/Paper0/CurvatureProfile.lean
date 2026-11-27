import Paper0.RepeatedLayout
import Paper0.GaussianQuadraticVariance

/-! The three-point crossed example. The omitted curvature is unchanged by
the fitted projection, and every fitted-grid contrast has the same variance
inflation after standardisation. -/
open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
namespace P0.CurvatureProfile
open ResidualProcesses GeneralProjection GeneralPenrose ProjectionGeometry
noncomputable def x : Fin 3 → ℝ := ![-1,0,1]
noncomputable def q : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹,-2*(Real.sqrt 2)⁻¹,(Real.sqrt 2)⁻¹]

theorem geometry :
    (∑ i, q i)=0 ∧ (∑ i, q i*x i)=0 ∧ (∑ i, (q i)^2)=3 := by
  have h : ((Real.sqrt 2)⁻¹)^2=(1/2:ℝ) := by rw [inv_pow,Real.sq_sqrt (by norm_num)]; norm_num
  constructor
  · simp [Fin.sum_univ_succ,q]; ring
  constructor
  · simp [Fin.sum_univ_succ,q,x]
  · simp only [Fin.sum_univ_succ,q,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,Fin.isValue,Fin.cons_zero,Fin.cons_succ,Finset.sum_empty,mul_pow]
    norm_num [h]

theorem profile (f : Fin 3 → ℝ) : ∃ a : ℝ, RepeatedLayout.contrast x f=a • q := by
  let c := RepeatedLayout.contrast x f
  obtain ⟨hc,hx⟩ := RepeatedLayout.orthogonal x f
  change (∑ i, c i)=0 at hc
  change (∑ i, c i*x i)=0 at hx
  norm_num [Fin.sum_univ_succ,x] at hc hx
  refine ⟨c 0*Real.sqrt 2,?_⟩
  change c=_; ext i; fin_cases i <;> norm_num [q,Pi.smul_apply] <;>
    (try field_simp) <;> nlinarith

theorem projection {G L : Type*} [Fintype G] [DecidableEq G] [Fintype L] [DecidableEq L]
    (load : G → L → ℝ) (a : G → ℝ) :
    let v := fun p : G × Fin 3 ↦ a p.1*q p.2
    residualMatrix (RepeatedLayout.design x load) *ᵥ v=v := by
  intro v
  apply residual_fixed_on_orthogonal
  ext j
  change (∑ p : G × Fin 3, RepeatedLayout.design x load p j * (a p.1*q p.2))=0
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero; intro g _
  cases j with
  | inl j => cases j <;> simp [RepeatedLayout.design,RepeatedLayout.localDesign,Fin.sum_univ_succ,x,q] <;> ring
  | inr l => simp [RepeatedLayout.design,Fin.sum_univ_succ,q]; ring

theorem energy {G : Type*} [Fintype G] (a : G → ℝ) :
    (∑ p : G × Fin 3, (a p.1*q p.2)^2)=3*∑ g, (a g)^2 := by
  simp only [Fintype.sum_prod_type,mul_pow,← mul_sum,geometry.2.2,← sum_mul,mul_comm]

theorem moment (f : Fin 3 → ℝ) (s t : ℝ) :
    let c := RepeatedLayout.contrast x f
    s*(∑ i, (c i)^2)+t*(c ⬝ᵥ q)^2=(s+3*t)*∑ i, (c i)^2 := by
  intro c
  obtain ⟨a,h⟩ := profile f
  change c=a • q at h; rw [h]
  have qnorm : q ⬝ᵥ q=3 := by simpa only [dotProduct,← sq] using geometry.2.2
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum,smul_dotProduct,qnorm,geometry.2.2]
  ring
end P0.CurvatureProfile
