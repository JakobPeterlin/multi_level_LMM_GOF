import ResidualProcesses.ScaleConvolutionModel

/-! **Lemma `lem:relative-scale`**, assembled.

* `relative_scale_small`: quantile identification gives `I_n → I` and
  `λ_n = c/I_n → λ_0 = c/I` in probability, for the implemented relative scale
  `relScale c I_n` (`c/I_n` when `I_n > 0`, an arbitrary positive value otherwise);
* `scale_ratio_bounded`: `σ̂ → σ > 0` makes `σ/σ̂` bounded in probability;
* `unifSmall_finite`: joint conclusions over a finite collection of multipliers `c`;
* `relative_scale_lemma_OS`, `relative_scale_lemma_F`: the lemma's primary and
  smoothed-cdf conclusions for the `O_S` and `F` processes, starting from the empirical
  ordering cdf and its quantiles; `ScaleConvolutionModel.secondary_relative_scale`
  gives the secondary conclusion. -/

open MeasureTheory ProbabilityTheory Filter Topology Set Finset Matrix
open scoped ENNReal

namespace ResidualProcesses
namespace ScaleConvolutionLemma

open ScaleConvolution ScaleConvolutionRelative ScaleConvolutionModel StochasticBounds
open QuinticSmoothing OrderingReplacementSmooth RandomLMMKernels

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The relative scale `c/I_n`, with an arbitrary positive value on `{I_n ≤ 0}`. -/
noncomputable def relScale (c In : ℝ) : ℝ := if 0 < In then c / In else 1

theorem relScale_pos {c : ℝ} (hc : 0 < c) (In : ℝ) : 0 < relScale c In := by
  unfold relScale
  split_ifs with h
  · exact div_pos hc h
  · exact one_pos

/-- **Quantile identification of the relative scale.**  If the empirical ordering cdf
`Ĵ_n` converges uniformly in probability to `J`, whose 5% and 95% quantiles `q₁, q₂` are
uniquely identified (`J(q − ε) < u < J(q + ε)` for all `ε > 0`) with `I = q₂ − q₁ > 0`, and
`q̂₁, q̂₂` are empirical quantiles, then `I_n = q̂₂ − q̂₁ → I` and
`relScale c I_n → c/I` in probability. -/
theorem relative_scale_small (P : ℕ → Measure Ω) (Jh : ℕ → Ω → ℝ → ℝ)
    (hmono : ∀ n ω, Monotone (Jh n ω)) (J : ℝ → ℝ)
    (hJ : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P n {ω | ∃ x, δ < |Jh n ω x - J x|}) atTop (𝓝 0))
    {q1 q2 : ℝ} (hid1 : ∀ ε : ℝ, 0 < ε → J (q1 - ε) < 0.05 ∧ 0.05 < J (q1 + ε))
    (hid2 : ∀ ε : ℝ, 0 < ε → J (q2 - ε) < 0.95 ∧ 0.95 < J (q2 + ε)) (hI : 0 < q2 - q1)
    (q1h q2h : ℕ → Ω → ℝ) (hq1 : ∀ n ω, IsQuantile (Jh n ω) 0.05 (q1h n ω))
    (hq2 : ∀ n ω, IsQuantile (Jh n ω) 0.95 (q2h n ω)) {c : ℝ} (hc : 0 < c) :
    Small P (fun n ω ↦ (q2h n ω - q1h n ω) - (q2 - q1)) ∧
      Small P (fun n ω ↦ relScale c (q2h n ω - q1h n ω) - c / (q2 - q1)) := by
  have h1 := quantile_small P Jh hmono J hJ hid1 q1h hq1
  have h2 := quantile_small P Jh hmono J hJ hid2 q2h hq2
  have hr := range_small P q1h q2h q1 q2 h1 h2
  refine ⟨hr, ?_⟩
  apply scale_small P (fun n ω ↦ q2h n ω - q1h n ω) hI hc hr
  intro n ω h
  unfold relScale
  have hpos : 0 < q2h n ω - q1h n ω := by linarith
  simp only [hpos, ↓reduceIte]

/-- `σ̂ → σ > 0` in probability makes `σ/σ̂` bounded in probability. -/
theorem scale_ratio_bounded (P : ℕ → Measure Ω) (σh : ℕ → Ω → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (h : Small P (fun n ω ↦ σh n ω - σ)) : Bounded P (fun n ω ↦ σ / σh n ω) := by
  intro η hη
  refine ⟨2, two_pos, ?_⟩
  have hev := (h (σ/2) (by positivity)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  filter_upwards [hev] with n hn
  refine lt_of_le_of_lt (measure_mono ?_) hn
  intro ω hω
  simp only [mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  by_contra hcon
  push Not at hcon
  have hd := abs_le.mp hcon
  have hpos : σ/2 ≤ σh n ω := by linarith [hd.1]
  have hσh : 0 < σh n ω := by linarith
  rw [abs_of_pos (div_pos hσ hσh), lt_div_iff₀ hσh] at hω
  linarith

/-- Joint conclusions over a finite collection: finitely many uniformly small paths are
uniformly small together. -/
theorem unifSmall_finite {ι T : Type*} (F : Finset ι) (P : ℕ → Measure Ω)
    (X : ι → ℕ → Ω → T → ℝ) (h : ∀ c ∈ F, UnifSmall P (X c)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ∃ c ∈ F, ∃ t, ε < |X c n ω t|}) atTop (𝓝 0) := by
  intro ε hε
  have hsum := tendsto_finsetSum F (fun c hc ↦ h c hc ε hε)
  simp only [Finset.sum_const_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    (fun n ↦ ?_)
  have hsub : {ω | ∃ c ∈ F, ∃ t, ε < |X c n ω t|} ⊆ ⋃ c ∈ F, {ω | ∃ t, ε < |X c n ω t|} := by
    rintro ω ⟨c, hc, ht⟩
    simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨c, hc, ht⟩
  exact (measure_mono hsub).trans (measure_biUnion_finset_le F _)

/-- **Lemma `lem:relative-scale` for the `O_S` process** (primary and cdf conclusions):
from the empirical ordering cdf with identified quantiles and positive central range,
the relative scale `λ_n = relScale c I_n` satisfies `I_n → I`,
`sup_t |Ŵ_{n,λ_n} − Ŵ_{n,λ_0}| → 0` and `sup_t |F̂_{n,λ_n} − F̂_{n,λ_0}| → 0` in
probability, `λ_0 = c/I`, under (V1)–(V3) and `σ̂ → σ > 0`. -/
theorem relative_scale_lemma_OS (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (p K : ℕ)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hΓ : ∀ m (x : Fin (N m) → ℝ), ((Γ m).transpose *ᵥ x) ⬝ᵥ ((Γ m).transpose *ᵥ x) ≤ x ⬝ᵥ x)
    (y : (m : ℕ) → Ω → Fin (N m) → ℝ) (hy : ∀ m, Measurable (y m))
    (u : (m : ℕ) → Ω → Fin K → Fin (N m) → ℝ)
    (hind : ∀ m, IndepFun (fun ω ↦ (y m ω, u m ω)) (fun ω ↦ Γ m *ᵥ ξ m ω) P)
    (d : (m : ℕ) → Ω → Fin p → ℝ) (γ : (m : ℕ) → Ω → Fin K → ℝ)
    (r : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (M : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CM : ℝ) (hCM : 0 ≤ CM)
    (hM : ∀ m (v : Fin p → ℝ), ∑ i, ((M m *ᵥ v) i)^2 ≤ CM^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (BX : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CB : ℝ) (hCB : 0 ≤ CB)
    (hBX : ∀ m (v : Fin p → ℝ), ∑ i, ((BX m *ᵥ v) i)^2 ≤ CB^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • d m ω))
    (hγ : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ m ω))
    (hu2 : Bounded (fun _ ↦ P) (fun m ω (k : Fin K) ↦ (N m : ℝ)⁻¹ * ∑ i, (u m ω k i)^2))
    (hr : Small (fun _ ↦ P) (fun m ω ↦ Real.sqrt (∑ i, (r m ω i)^2)))
    (σh : ℕ → Ω → ℝ) {σ : ℝ} (hσ : 0 < σ) (hσh : Small (fun _ ↦ P) (fun m ω ↦ σh m ω - σ))
    (Jh : ℕ → Ω → ℝ → ℝ) (hmono : ∀ n ω, Monotone (Jh n ω)) (J : ℝ → ℝ)
    (hJ : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P {ω | ∃ x, δ < |Jh n ω x - J x|}) atTop (𝓝 0))
    {q1 q2 : ℝ} (hid1 : ∀ ε : ℝ, 0 < ε → J (q1 - ε) < 0.05 ∧ 0.05 < J (q1 + ε))
    (hid2 : ∀ ε : ℝ, 0 < ε → J (q2 - ε) < 0.95 ∧ 0.95 < J (q2 + ε)) (hI : 0 < q2 - q1)
    (q1h q2h : ℕ → Ω → ℝ) (hq1 : ∀ n ω, IsQuantile (Jh n ω) 0.05 (q1h n ω))
    (hq2 : ∀ n ω, IsQuantile (Jh n ω) 0.95 (q2h n ω)) {c : ℝ} (hc : 0 < c) :
    let yhat := fun m ω ↦ y m ω + M m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k + r m ω
    let ehat := fun m ω ↦ (σ / σh m ω) • (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω)
    let lam := fun m ω ↦ relScale c (q2h m ω - q1h m ω)
    Small (fun _ ↦ P) (fun m ω ↦ (q2h m ω - q1h m ω) - (q2 - q1)) ∧
    UnifSmall (fun _ ↦ P) (fun m ω t ↦
      SmoothWeights.process (weight (lam m ω) (relScale_pos hc _)) (yhat m ω) (ehat m ω) t -
      SmoothWeights.process (weight (c / (q2 - q1)) (div_pos hc hI)) (yhat m ω) (ehat m ω) t) ∧
    UnifSmall (fun _ ↦ P) (fun m ω t ↦
      smoothPath (fun _ ↦ (1 : ℝ) / N m) (yhat m ω) (lam m ω) t -
      smoothPath (fun _ ↦ (1 : ℝ) / N m) (yhat m ω) (c / (q2 - q1)) t) := by
  intro yhat ehat lam
  obtain ⟨hIn, hlam⟩ := relative_scale_small (fun _ ↦ P) Jh hmono J hJ hid1 hid2 hI q1h q2h
    hq1 hq2 hc
  refine ⟨hIn, ?_, ?_⟩
  · exact fitted_relative_scale_OS P N hN p K ξ hξm hξ Γ hΓ y hy u hind d γ r M CM hCM hM
      BX CB hCB hBX hd hγ hu2 hr (fun m ω ↦ σ / σh m ω)
      (scale_ratio_bounded (fun _ ↦ P) σh hσ hσh) lam (div_pos hc hI)
      (fun m ω ↦ relScale_pos hc _) hlam
  · exact cdf_replacement (fun _ ↦ P) N yhat lam (div_pos hc hI) (fun m ω ↦ relScale_pos hc _)
      hlam

/-- **Lemma `lem:relative-scale` for the `F` process** (primary and cdf conclusions),
with the whitening expansion of Theorem `thm:covariance-replacement`(b). -/
theorem relative_scale_lemma_F (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (p K' : ℕ)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (σ : ℝ) (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (Wt : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ) (hWt : ∀ m, Wt m * (σ • S m) = 1)
    (U : (m : ℕ) → Fin (N m) → ℝ)
    (Xd : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hCX : 0 ≤ CX)
    (hXd : ∀ m (v : Fin p → ℝ), ∑ i, ((Xd m *ᵥ v) i)^2 ≤ CX^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (CB : ℝ) (hCB : 0 ≤ CB)
    (hBX : ∀ m (v : Fin p → ℝ), ∑ i, (((Wt m * Xd m) *ᵥ v) i)^2 ≤ CB^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (d : (m : ℕ) → Ω → Fin p → ℝ)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • d m ω))
    (γ' : (m : ℕ) → Ω → Fin K' → ℝ)
    (hγ' : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ' m ω))
    (M' : (m : ℕ) → Fin K' → Matrix (Fin (N m)) (Fin (N m)) ℝ) (C' : ℝ) (hC' : 0 ≤ C')
    (hMS : ∀ m k (x : Fin (N m) → ℝ), ∑ i, (((M' m k * S m) *ᵥ x) i)^2 ≤ C'^2 * ∑ i, (x i)^2)
    (CMX : ℝ) (hCMX : 0 ≤ CMX)
    (hMX : ∀ m k (v : Fin p → ℝ),
      ∑ i, (((M' m k * Xd m) *ᵥ v) i)^2 ≤ CMX^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (Rn : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ) (ρ : ℕ → Ω → ℝ)
    (hρ : ∀ m ω (x : Fin (N m) → ℝ),
      ∑ i, (((Rn m ω * S m) *ᵥ x) i)^2 ≤ (ρ m ω)^2 * ∑ i, (x i)^2)
    (hρX : ∀ m ω (v : Fin p → ℝ),
      ∑ i, (((Rn m ω * Xd m) *ᵥ v) i)^2 ≤ (ρ m ω)^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (hρS : Small (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * ρ m ω))
    (Jh : ℕ → Ω → ℝ → ℝ) (hmono : ∀ n ω, Monotone (Jh n ω)) (J : ℝ → ℝ)
    (hJ : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P {ω | ∃ x, δ < |Jh n ω x - J x|}) atTop (𝓝 0))
    {q1 q2 : ℝ} (hid1 : ∀ ε : ℝ, 0 < ε → J (q1 - ε) < 0.05 ∧ 0.05 < J (q1 + ε))
    (hid2 : ∀ ε : ℝ, 0 < ε → J (q2 - ε) < 0.95 ∧ 0.95 < J (q2 + ε)) (hI : 0 < q2 - q1)
    (q1h q2h : ℕ → Ω → ℝ) (hq1 : ∀ n ω, IsQuantile (Jh n ω) 0.05 (q1h n ω))
    (hq2 : ∀ n ω, IsQuantile (Jh n ω) 0.95 (q2h n ω)) {c : ℝ} (hc : 0 < c) :
    let uhat := fun m ω ↦ U m + Xd m *ᵥ d m ω
    let rhat := fun m ω ↦ σ • (S m *ᵥ ξ m ω) - Xd m *ᵥ d m ω
    let What := fun m ω ↦ Wt m + ∑ k, γ' m ω k • M' m k + Rn m ω
    let lam := fun m ω ↦ relScale c (q2h m ω - q1h m ω)
    Small (fun _ ↦ P) (fun m ω ↦ (q2h m ω - q1h m ω) - (q2 - q1)) ∧
    UnifSmall (fun _ ↦ P) (fun m ω t ↦
      SmoothWeights.process (weight (lam m ω) (relScale_pos hc _)) (uhat m ω)
        (What m ω *ᵥ rhat m ω) t -
      SmoothWeights.process (weight (c / (q2 - q1)) (div_pos hc hI)) (uhat m ω)
        (What m ω *ᵥ rhat m ω) t) ∧
    UnifSmall (fun _ ↦ P) (fun m ω t ↦
      smoothPath (fun _ ↦ (1 : ℝ) / N m) (uhat m ω) (lam m ω) t -
      smoothPath (fun _ ↦ (1 : ℝ) / N m) (uhat m ω) (c / (q2 - q1)) t) := by
  intro uhat rhat What lam
  obtain ⟨hIn, hlam⟩ := relative_scale_small (fun _ ↦ P) Jh hmono J hJ hid1 hid2 hI q1h q2h
    hq1 hq2 hc
  refine ⟨hIn, ?_, ?_⟩
  · exact fitted_relative_scale_F P N hN p K' ξ hξm hξ σ S Wt hWt U Xd CX hCX hXd CB hCB hBX d hd
      γ' hγ' M' C' hC' hMS CMX hCMX hMX Rn ρ hρ hρX hρS lam (div_pos hc hI)
      (fun m ω ↦ relScale_pos hc _) hlam
  · exact cdf_replacement (fun _ ↦ P) N uhat lam (div_pos hc hI) (fun m ω ↦ relScale_pos hc _)
      hlam

end ScaleConvolutionLemma
end ResidualProcesses
