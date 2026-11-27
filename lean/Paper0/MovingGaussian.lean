import Paper0.ProfileMultiplier

/-! Gaussian approximation for corrected unit multipliers with a changing
fitted covariance. The covariance can be singular and need not have a limit. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix Set Finset
namespace P0.MovingGaussian
open ResidualProcesses FiniteGaussianLaws RadialGeneral ProfileMultiplier
variable {J : Type*} [Fintype J] [DecidableEq J]
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (mean : ∫ x, x ∂μ=0) (second : ∫ x, x^2 ∂μ=1)
include mean second

theorem uniform (C ε : ℝ) (he : 0<ε) : ∃ δ>0, ∀ (m : ℕ) (a : Fin m → J → ℝ)
    (K : Matrix J J ℝ), K.PosSemidef → (∀ i j, |K i j| ≤ C) →
    (∀ i j, |(∑ g, a g i*a g j)-K i j| < δ) → (∀ g j, |a g j| < δ) →
    blDistance (multiplierLaw μ a) (centeredLaw K) < ε := by
  classical
  by_contra h
  push Not at h
  choose N A K psd bounded gram small far using fun n : ℕ ↦ h (1/((n:ℝ)+1)) (by positivity)
  let box : Set (J → J → ℝ) := Icc (fun _ _ : J ↦ -C) (fun _ _ : J ↦ C)
  have in_box n : (fun i j ↦ K n i j) ∈ box := ⟨fun i j ↦ (abs_le.mp (bounded n i j)).1,
    fun i j ↦ (abs_le.mp (bounded n i j)).2⟩
  obtain ⟨L,_,k,hk,cv⟩ := isCompact_Icc.tendsto_subseq in_box
  change Tendsto (fun n ↦ K (k n)) atTop (𝓝 (L : Matrix J J ℝ)) at cv
  have ps : Matrix.PosSemidef L := Matrix.posSemidef_is_closed.mem_of_tendsto cv (Eventually.of_forall fun n ↦ psd (k n))
  have entry i j : Tendsto (fun n ↦ K (k n) i j) atTop (𝓝 (L i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp cv i) j
  have rate : Tendsto (fun n ↦ 1/((k n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hk.tendsto_atTop
  have gram' (i j : J) : Tendsto (fun n ↦ ∑ g, A (k n) g i * A (k n) g j) atTop (𝓝 (L i j)) := by
    have err : Tendsto (fun n ↦ (∑ g, A (k n) g i * A (k n) g j) - K (k n) i j) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n ↦ (gram (k n) i j).le) rate
    exact (zero_add (L i j)) ▸ ((err.add (entry i j)).congr (fun n ↦ sub_add_cancel _ _))
  have small' (i : J) (η : ℝ) (hp : 0 < η) : ∀ᶠ n in atTop, ∀ g, |A (k n) g i| ≤ η := by
    filter_upwards [rate.eventually (ge_mem_nhds hp)] with n hn g
    exact (small (k n) g i).le.trans hn
  have clt := multiplier_clt_seq μ mean second L ps (fun n ↦ N (k n)) (fun n ↦ A (k n)) gram' small'
  obtain ⟨δ,hδ,near⟩ := centered_bl_continuity L ps (ε/2) (half_pos he)
  have eventually_near : ∀ᶠ n in atTop, ∀ i j, |K (k n) i j-L i j| < δ := by
    apply Filter.eventually_all.mpr; intro i; apply Filter.eventually_all.mpr; intro j
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (entry i j) δ hδ)
  obtain ⟨n,hn,hn'⟩ := (eventually_near.and (clt.eventually (gt_mem_nhds (half_pos he)))).exists
  haveI : IsProbabilityMeasure (centeredLaw L) := centeredLaw_probability _
  have tri := blDistance_triangle (multiplierLaw μ (A (k n))) (centeredLaw L) (centeredLaw (K (k n)))
  rw [blDistance_comm (centeredLaw L)] at tri
  linarith [near _ (psd (k n)) hn,far (k n)]

end P0.MovingGaussian
