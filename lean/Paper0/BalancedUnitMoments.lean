import Paper0.ProfileScores
import ResidualProcesses.NonGaussianCLTEnergy

/-! The fourth-moment calculation for units that consist of complete
profiles. The independent observation errors can have different laws and
the units can have different sizes. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
namespace P0.BalancedUnitMoments
open ResidualProcesses NonGaussianCLT
variable {Ω I U : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Fintype U]

theorem fourth (P : Measure Ω) [IsProbabilityMeasure P] (e : I → Ω → ℝ)
    (me : ∀ i, Measurable (e i)) (hi : iIndepFun e P) (int : ∀ i, Integrable (fun z ↦ e i z^4) P)
    (mean : ∀ i, ∫ z, e i z ∂P=0) (v M : ℝ) (var : ∀ i, ∫ z, e i z^2 ∂P=v)
    (m4 : ∀ i, ∫ z, e i z^4 ∂P≤M) (a : I → ℝ) :
    let s := fun z ↦ ∑ i, a i*e i z
    let A := ∑ i, (a i)^2
    Integrable (fun z ↦ s z^4) P ∧ (∫ z, s z^4 ∂P)≤(8*M+10*v^2)*A^2 := by
  intro s A
  let H : Matrix I I ℝ := fun i j ↦ a i*a j
  have sym : H.transpose=H := by ext i j; exact mul_comm _ _
  have tr : H.trace=A := by simp [H,A,trace,Matrix.diag,sq]
  have en : (∑ i, ∑ j, (H i j)^2)=A^2 := by
    calc _ = ∑ i, (a i)^2*A := by simp only [H,A,mul_pow,mul_sum]
         _ = _ := by rw [← sum_mul,← sq]
  have eq (z : Ω) : (∑ i, ∑ j, e i z*H i j*e j z)=s z^2 := by
    simp only [s,sq,Finset.sum_mul_sum]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; dsimp [H]; ring
  have i4 := energy_quad_sq_integrable (P:=P) 0 me int H
  simp_rw [eq,zero_mul,sub_zero,← pow_mul] at i4
  have i2 := energy_quad_sq_integrable (P:=P) v me int H
  have v2 := energy_quad_variance_bound v M me hi int mean var m4 H sym
  simp_rw [eq,tr] at i2 v2
  rw [en] at v2
  refine ⟨i4,?_⟩
  have z (x : Ω) : s x^4≤2*(s x^2-v*A)^2+2*(v*A)^2 := by nlinarith [sq_nonneg (s x^2-2*(v*A))]
  have h : (∫ x,s x^4 ∂P) ≤ ∫ x, 2*(s x^2-v*A)^2+2*(v*A)^2 ∂P := integral_mono i4 ((i2.const_mul 2).add (integrable_const (2*(v*A)^2))) z
  rw [integral_add (i2.const_mul 2) (integrable_const _),integral_const_mul,integral_const] at h
  simp only [probReal_univ,one_smul] at h
  nlinarith

/-- Summing over the partition costs one maximal unit energy. The weights
already include the common factor one over the square root of sample size. -/
theorem partition (P : Measure Ω) [IsProbabilityMeasure P] (e : I → Ω → ℝ)
    (me : ∀ i, Measurable (e i)) (hi : iIndepFun e P) (int : ∀ i, Integrable (fun z ↦ e i z^4) P)
    (mean : ∀ i, ∫ z, e i z ∂P=0) (v M : ℝ) (hM : 0≤M) (var : ∀ i, ∫ z, e i z^2 ∂P=v)
    (m4 : ∀ i, ∫ z, e i z^4 ∂P≤M) (a : U → I → ℝ) (b S : ℝ) (bp : 0≤b)
    (unit : ∀ u, ∑ i, (a u i)^2≤b) (total : (∑ u, ∑ i, (a u i)^2)≤S) :
    (∑ u, ∫ z, (∑ i, a u i*e i z)^4 ∂P) ≤ (8*M+10*v^2)*(b*S) := by
  let C := 8*M+10*v^2
  have nn : 0≤C := by dsimp [C]; positivity
  have ub u := (fourth P e me hi int mean v M var m4 (a u)).2
  calc _ ≤ ∑ u, C*(b*(∑ i, (a u i)^2)) := by
           apply sum_le_sum; intro u _
           apply (ub u).trans; apply mul_le_mul_of_nonneg_left _ nn
           rw [sq]; exact mul_le_mul_of_nonneg_right (unit u) (sum_nonneg (fun _ _ ↦ sq_nonneg _))
         _ ≤ _ := by rw [← mul_sum,← mul_sum]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left total bp) nn
end P0.BalancedUnitMoments
