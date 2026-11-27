import Paper0.CurvatureEnergy
import Paper0.BalancedRanks
import ResidualProcesses.GaussianRadialEnergy

/-! Studentisation and the two-sided Gaussian rejection probability in the
three-point crossed design with a pair-specific random curvature. -/
open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
namespace P0.CurvatureScale
open ResidualProcesses StochasticBounds
variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]

theorem decomposition (R : Matrix I I ℝ) (sym : R.transpose = R) (v e : I → ℝ)
    (fixes : R *ᵥ v = v) (σ : ℝ) :
    let y := v + σ • (R *ᵥ e)
    y ⬝ᵥ y = v ⬝ᵥ v + 2*σ*(v ⬝ᵥ e) + σ^2*((R *ᵥ e) ⬝ᵥ (R *ᵥ e)) := by
  intro y
  have cross : v ⬝ᵥ (R *ᵥ e) = v ⬝ᵥ e := by
    rw [dotProduct_mulVec,← mulVec_transpose,sym,fixes]
  dsimp only [y]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm (R *ᵥ e) v,cross]
  ring

theorem rank_ratio (s i r : ℕ → ℝ) (hs : Tendsto s atTop atTop) (hi : Tendsto i atTop atTop)
    (hspos : ∀ k, 0 < s k) (hipos : ∀ k, 0 < i k)
    (rank : ∀ k, r k+s k+i k=3*s k*i k) :
    Tendsto (fun k ↦ r k/(3*s k*i k)) atTop (𝓝 1) := by
  have a : Tendsto (fun k ↦ (1:ℝ)/s k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have b : Tendsto (fun k ↦ (1:ℝ)/i k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hi
  have lim : Tendsto (fun k ↦ 1-(1/s k+1/i k)/3) atTop (𝓝 (1:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub ((a.add b).div_const 3)
  apply lim.congr; intro k
  field_simp [(hspos k).ne',(hipos k).ne']
  linarith [rank k]

theorem studentised (P : ℕ → Measure Ω) (a c e : ℕ → Ω → ℝ) (n r : ℕ → ℝ)
    (σ τ : ℝ) (a0 : Small P (fun k z ↦ a k z-τ)) (c0 : Small P c)
    (e0 : Small P (fun k z ↦ e k z-r k/n k)) (ratio : Tendsto (fun k ↦ r k/n k) atTop (𝓝 1))
    (pos : ∀ k, 0 < n k) (rank : ∀ k, 0 < r k) :
    Small P (fun k z ↦ (a k z+2*σ*c k z+σ^2*e k z)/(r k/n k)-(τ+σ^2)) := by
  let ρ := fun k ↦ r k/n k
  have hρ : ∀ k, 0 < ρ k := fun k ↦ div_pos (rank k) (pos k)
  have deterministic : Small P (fun k _ ↦ τ*(1-ρ k)) := by
    intro ε he
    have cv : Tendsto (fun k ↦ τ*(1-ρ k)) atTop (𝓝 0) := by
      simpa [ρ] using (tendsto_const_nhds (x:=τ)).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub ratio)
    apply tendsto_const_nhds.congr'
    filter_upwards [cv.norm.eventually (gt_mem_nhds (by simpa using he : ‖(0:ℝ)‖<ε))] with k hk
    simp only [not_lt_of_ge hk.le,Set.ofPred_false,measure_empty]
  let d := fun k z ↦ (a k z-τ)+2*σ*c k z+σ^2*(e k z-ρ k)+τ*(1-ρ k)
  have small : Small P d := small_add _ _ _ (small_add _ _ _ (small_add _ _ _ a0
    (small_const_mul P _ c0 (2*σ))) (small_const_mul P _ e0 (σ^2))) deterministic
  intro ε he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (small (ε/2) (half_pos he))
    (Eventually.of_forall (fun k ↦ zero_le)) ?_
  filter_upwards [ratio.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ)<1))] with k hk
  apply measure_mono; intro z hz
  change ε < ‖(a k z+2*σ*c k z+σ^2*e k z)/(ρ k)-(τ+σ^2)‖ at hz
  have eq : (a k z+2*σ*c k z+σ^2*e k z)/(ρ k)-(τ+σ^2) = d k z/ρ k := by
    dsimp only [d]; field_simp [(hρ k).ne']; ring
  rw [eq,Real.norm_eq_abs,abs_div,abs_of_pos (hρ k),lt_div_iff₀ (hρ k)] at hz
  change ε/2 < ‖d k z‖
  rw [Real.norm_eq_abs]
  change 1/2<ρ k at hk
  nlinarith [mul_pos he (sub_pos.mpr hk)]

/-- The value at the standard normal 97.5th percentile is the rejection
probability in the equal-variance example. -/
theorem gaussian_rejection (q s : ℝ) (hq : 0<q) (hs : 0<s) :
    (gaussianReal 0 1).real {z | q ≤ |s*z|} = 2*(gaussianReal 0 1).real (Iic (-(q/s))) := by
  let μ := gaussianReal 0 1
  have ht : 0 < q/s := div_pos hq hs
  have splits : {z : ℝ | q ≤ |s*z|} = Iic (-(q/s)) ∪ Ici (q/s) := by
    ext x
    simp only [mem_ofPred_eq,mem_union,mem_Iic,mem_Ici,abs_mul,abs_of_pos hs]
    rw [← div_le_iff₀' hs,le_abs]
    constructor <;> rintro (h|h)
    · exact Or.inr h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl h
  have sym : μ.map (fun z : ℝ ↦ -z)=μ := by simp [μ,gaussianReal_map_neg]
  have reflect : μ.real (Ici (q/s))=μ.real (Iic (-(q/s))) := by
    conv_rhs => rw [← sym,Measure.real,Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1
    ext z; simp
  change μ.real _=_
  rw [splits,measureReal_union _ measurableSet_Ici,reflect]
  · ring
  · exact Set.disjoint_left.mpr (fun x hx hy ↦ (not_le.mpr (by linarith : -(q/s)<q/s)) (hy.trans hx))
end P0.CurvatureScale
