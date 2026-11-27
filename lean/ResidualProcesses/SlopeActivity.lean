import ResidualProcesses.BalancedDesign

/-! Weighted slope small balls and deterministic good-cell bounds. -/

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal

namespace ResidualProcesses
namespace SlopeActivity

open ComponentPrediction ComponentRecovery

variable {C Ω : Type*} [Fintype C] [MeasurableSpace Ω]

noncomputable def mass (p : C → ℝ) (A : C → Prop) : ℝ := by
  classical
  exact ∑ c, if A c then p c else 0

theorem mass_eq_sum (p : C → ℝ) (A : C → Prop) [DecidablePred A] :
    mass p A=∑ c, if A c then p c else 0 := by
  unfold mass
  apply sum_congr rfl
  intro c _
  by_cases h : A c <;> simp [h]

theorem mass_nonneg (p : C → ℝ) (hp : ∀ c, 0 ≤ p c) (A : C → Prop) :
    0 ≤ mass p A := by
  classical
  exact sum_nonneg (fun c _ ↦ by split_ifs <;> simp [hp c])

theorem mass_le_one (p : C → ℝ) (hp : ∀ c, 0 ≤ p c) (hmass : ∑ c, p c=1)
    (A : C → Prop) : mass p A ≤ 1 := by
  classical
  rw [← hmass]
  exact sum_le_sum (fun c _ ↦ by split_ifs <;> simp [hp c])

theorem small_slope_or_error (fit B δ : ℝ) (hδ : 0 < δ)
    (hf : |fit| ≤ δ) : |B| ≤ 2*δ ∨ δ < |fit-B| := by
  by_cases hb : |B| ≤ 2*δ
  · exact Or.inl hb
  · right
    have h := abs_add_le (B-fit) fit
    rw [sub_add_cancel,abs_sub_comm B fit] at h
    linarith [not_le.mp hb]

/-- The three bad-cell controls imply positive good-cell weight. This
bound is pointwise and permits arbitrary dependencies between cells. -/
theorem good_mass_bound (p A fitB B : C → ℝ)
    (hp : ∀ c, 0 ≤ p c) (hmass : ∑ c, p c=1)
    (δ M : ℝ) (hδ : 0 < δ) (hM : 0 < M) :
    1-mass p (fun c ↦ |A c| ≤ M ∧ δ < |fitB c|) ≤
      mass p (fun c ↦ |B c| ≤ 2*δ)+
        energy p (fun c ↦ fitB c-B c)/δ^2+energy p A/M^2 := by
  classical
  have hpoint c : p c-(if |A c| ≤ M ∧ δ < |fitB c| then p c else 0) ≤
      (if |B c| ≤ 2*δ then p c else 0)+
        p c*(fitB c-B c)^2/δ^2+p c*(A c)^2/M^2 := by
    have hpc := hp c
    have herror : 0 ≤ p c*(fitB c-B c)^2/δ^2 := by positivity
    have hcenter : 0 ≤ p c*(A c)^2/M^2 := by positivity
    by_cases hg : |A c| ≤ M ∧ δ < |fitB c|
    · simp only [if_pos hg,sub_self]
      split_ifs <;> linarith [hp c]
    · simp only [if_neg hg,sub_zero]
      by_cases hb : |B c| ≤ 2*δ
      · simp only [if_pos hb]
        linarith
      · simp only [if_neg hb,zero_add]
        by_cases hc : |A c| ≤ M
        · have hf : |fitB c| ≤ δ := by
            by_contra hh
            exact hg ⟨hc,lt_of_not_ge hh⟩
          have he := (small_slope_or_error (fitB c) (B c) δ hδ hf).resolve_left hb
          have hsq : δ^2 ≤ (fitB c-B c)^2 := by nlinarith [sq_abs (fitB c-B c)]
          have hbnd : p c ≤ p c*(fitB c-B c)^2/δ^2 :=
            (le_div_iff₀ (sq_pos_of_pos hδ)).mpr (mul_le_mul_of_nonneg_left hsq (hp c))
          linarith
        · have hsq : M^2 ≤ (A c)^2 := by nlinarith [not_le.mp hc,sq_abs (A c)]
          have hbnd : p c ≤ p c*(A c)^2/M^2 :=
            (le_div_iff₀ (sq_pos_of_pos hM)).mpr (mul_le_mul_of_nonneg_left hsq (hp c))
          linarith
  have hs := sum_le_sum (fun c (_ : c ∈ (univ : Finset C)) ↦ hpoint c)
  rw [mass_eq_sum p (fun c ↦ |A c| ≤ M ∧ δ < |fitB c|),
    mass_eq_sum p (fun c ↦ |B c| ≤ 2*δ)]
  simpa only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_div,
    hmass,energy] using hs

theorem quarter_good_mass (p A fitB B : C → ℝ)
    (hp : ∀ c, 0 ≤ p c) (hmass : ∑ c, p c=1)
    (δ M : ℝ) (hδ : 0 < δ) (hM : 0 < M)
    (hb : mass p (fun c ↦ |B c| ≤ 2*δ) ≤ 1/4)
    (he : energy p (fun c ↦ fitB c-B c)/δ^2 ≤ 1/4)
    (ha : energy p A/M^2 ≤ 1/4) :
    1/4 ≤ mass p (fun c ↦ |A c| ≤ M ∧ δ < |fitB c|) := by
  linarith [good_mass_bound p A fitB B hp hmass δ M hδ hM]

/-- A common cell-slope marginal law suffices: independence of cell
slopes is not needed for the expected weighted small-ball mass. -/
theorem common_law_mass (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (p : C → ℝ) (hmass : ∑ c, p c=1)
    (B : C → Ω → ℝ) (hB : ∀ c, HasLaw (B c) ν P) (δ : ℝ) :
    (∫ ω, mass p (fun c ↦ |B c ω| ≤ δ) ∂P)=ν.real {x | |x| ≤ δ} := by
  classical
  let f : ℝ → ℝ := Set.indicator {x | |x| ≤ δ} (fun _ ↦ 1)
  have hf : Integrable f ν := (integrable_const 1).indicator
    (measurableSet_le continuous_abs.measurable measurable_const)
  have hi c : Integrable (fun ω ↦ if |B c ω| ≤ δ then p c else 0) P := by
    convert ((hB c).integrable_comp hf).const_mul (p c) using 1
    funext ω
    simp [f,Function.comp_def,Set.indicator]
  have he c : (∫ ω, (if |B c ω| ≤ δ then p c else 0) ∂P)=
      p c*ν.real {x | |x| ≤ δ} := by
    calc
      _ = p c*(∫ ω, f (B c ω) ∂P) := by
        rw [← integral_const_mul]
        congr 1
        funext ω
        simp [f,Set.indicator]
      _ = p c*(∫ x, f x ∂ν) := by
        congr 1
        exact (hB c).integral_comp hf.aestronglyMeasurable
      _ = _ := by
        congr 1
        exact integral_indicator_one (measurableSet_le continuous_abs.measurable measurable_const)
  simp only [mass,integral_finset_sum _ (fun c _ ↦ hi c),he,← Finset.sum_mul,hmass,one_mul]

/-- Shrinking small balls converge to the mass at zero. Only a finite
measure and absence of that atom are required. -/
theorem smallballs_vanish (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hzero : ν {0}=0) :
    Tendsto (fun k : ℕ ↦ ν {x | |x| ≤ 1/((k : ℝ)+1)}) atTop (𝓝 0) := by
  apply CDFProbability.measure_events_tendsto_zero ν _
    (fun _ ↦ measurableSet_le continuous_abs.measurable measurable_const)
  have hne : ∀ᵐ x ∂ν, x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not,Set.setOf_eq_eq_singleton] using hzero
  filter_upwards [hne] with x hx
  have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds (abs_pos.mpr hx))
  exact he.mono (fun k hk ↦ not_le_of_gt hk)

theorem markov_nonnegative (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hi : Integrable X P) (hX : ∀ ω, 0 ≤ X ω)
    (a : ℝ) (ha : 0 < a) :
    P {ω | a < X ω} ≤ ENNReal.ofReal ((∫ ω, X ω ∂P)/a) := by
  have hmark := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hX) hi a
  have hmono : P.real {ω | a < X ω} ≤ P.real {ω | a ≤ X ω} :=
    measureReal_mono (Set.ofPred_subset_ofPred.mpr (fun _ h ↦ h.le))
  rw [← ofReal_measureReal (by finiteness : P {ω | a < X ω} ≠ ⊤)]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ ha).mpr
  nlinarith

def Activity (P : ℕ → Measure Ω) (c : ℕ → ℕ)
    (p : (n : ℕ) → Fin (c n) → ℝ) (B : (n : ℕ) → Ω → Fin (c n) → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
    (∫ ω, mass (p n) (fun j ↦ |B n ω j| ≤ δ) ∂P n)<η

/-- A common atom-free marginal slope law implies (SA) for arbitrary
triangular cell weights and arbitrary dependencies across cells. -/
theorem activity_of_common_law (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hzero : ν {0}=0)
    (c : ℕ → ℕ) (p : (n : ℕ) → Fin (c n) → ℝ) (hmass : ∀ n, ∑ j, p n j=1)
    (B : (n : ℕ) → Ω → Fin (c n) → ℝ) (hB : ∀ n j, HasLaw (fun ω ↦ B n ω j) ν (P n)) :
    Activity P c p B := by
  intro η hη
  have hlim : Tendsto (fun k : ℕ ↦ ν.real {x | |x| ≤ 1/((k : ℝ)+1)}) atTop (𝓝 0) := by
    simpa only [Measure.real,ENNReal.toReal_zero,Function.comp_def] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp (smallballs_vanish ν hzero)
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
  refine ⟨1/((k : ℝ)+1),by positivity,Eventually.of_forall (fun n ↦ ?_)⟩
  rw [common_law_mass (P n) ν (p n) (hmass n) (fun j ω ↦ B n ω j) (hB n)]
  exact hk

/-- A Gaussian slope has no atom at zero if either its mean or its
variance is nonzero, including the deterministic nonzero-slope case. -/
theorem gaussian_no_atom_zero (β : ℝ) (v : ℝ≥0) (h : β ≠ 0 ∨ v ≠ 0) :
    gaussianReal β v {0}=0 := by
  by_cases hv : v=0
  · rw [hv,gaussianReal_zero_var]
    have hb := h.resolve_right (not_not.mpr hv)
    simp [hb]
  · letI := nullSingletonClass_gaussianReal (μ := β) hv
    exact measure_singleton 0

theorem activity_of_gaussian_marginals (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (β : ℝ) (v : ℝ≥0) (h : β ≠ 0 ∨ v ≠ 0)
    (c : ℕ → ℕ) (p : (n : ℕ) → Fin (c n) → ℝ) (hmass : ∀ n, ∑ j, p n j=1)
    (B : (n : ℕ) → Ω → Fin (c n) → ℝ)
    (hB : ∀ n j, HasLaw (fun ω ↦ B n ω j) (gaussianReal β v) (P n)) :
    Activity P c p B :=
  activity_of_common_law P (gaussianReal β v) (gaussian_no_atom_zero β v h) c p hmass B hB

/-- The sampling good-cell assertion in the primitive grid argument:
slope activity, vanishing prediction error and tight fitted centre energy
produce one positive slope threshold and one finite centre bound for any
prescribed exceptional probability. -/
theorem good_cells_in_probability (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (c : ℕ → ℕ) (p : (n : ℕ) → Fin (c n) → ℝ)
    (hp : ∀ n j, 0 ≤ p n j) (hmass : ∀ n, ∑ j, p n j=1)
    (A fitB B : (n : ℕ) → Ω → Fin (c n) → ℝ)
    (hi : ∀ n δ, Integrable (fun ω ↦ mass (p n) (fun j ↦ |B n ω j| ≤ δ)) (P n))
    (hact : Activity P c p B)
    (herr : StochasticBounds.Small P (fun n ω ↦ energy (p n) (fun j ↦ fitB n ω j-B n ω j)))
    (hcenter : StochasticBounds.Bounded P (fun n ω ↦ energy (p n) (A n ω))) :
    ∀ η : ℝ, 0 < η → ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ ∀ᶠ n in atTop,
      P n {ω | mass (p n) (fun j ↦ |A n ω j| ≤ M ∧ δ < |fitB n ω j|)<1/4}<ENNReal.ofReal η := by
  intro η hη
  obtain ⟨τ,hτ,ht⟩ := hact (η/24) (by positivity)
  let δ := τ/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K,hK,hc⟩ := hcenter (η/3) (by positivity)
  let M := 2*(K+1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hMbound : K ≤ M^2/4 := by dsimp [M]; nlinarith [sq_nonneg K]
  have he := (herr (δ^2/4) (by positivity)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (show 0 < η/3 by positivity)))
  refine ⟨δ,M,hδ,hM,?_⟩
  filter_upwards [ht,hc,he] with n hn hcn hen
  let Bad := {ω | (1 : ℝ)/4 < mass (p n) (fun j ↦ |B n ω j| ≤ 2*δ)}
  let Err := {ω | δ^2/4 < ‖energy (p n) (fun j ↦ fitB n ω j-B n ω j)‖}
  let Center := {ω | K < ‖energy (p n) (A n ω)‖}
  have hb : P n Bad < ENNReal.ofReal (η/3) := by
    have hmk := markov_nonnegative (P n) _ (hi n (2*δ))
      (fun ω ↦ mass_nonneg (p n) (hp n) _) (1/4) (by norm_num)
    have hmean : (∫ ω, mass (p n) (fun j ↦ |B n ω j| ≤ 2*δ) ∂P n)<η/24 := by
      have heq : 2*δ=τ := by dsimp [δ]; ring
      rwa [heq]
    exact hmk.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith))
  have hsub : {ω | mass (p n) (fun j ↦ |A n ω j| ≤ M ∧ δ < |fitB n ω j|)<1/4} ⊆
      (Bad ∪ Err) ∪ Center := by
    intro ω hω
    by_contra hh
    have hb' : mass (p n) (fun j ↦ |B n ω j| ≤ 2*δ) ≤ 1/4 := by
      by_contra h
      exact hh (Or.inl (Or.inl (lt_of_not_ge h)))
    have he' : energy (p n) (fun j ↦ fitB n ω j-B n ω j)/δ^2 ≤ 1/4 := by
      have h : ‖energy (p n) (fun j ↦ fitB n ω j-B n ω j)‖ ≤ δ^2/4 := by
        by_contra h
        exact hh (Or.inl (Or.inr (lt_of_not_ge h)))
      rw [le_div_iff₀ (by norm_num : (0 : ℝ)<4)] at h
      apply (div_le_iff₀ (sq_pos_of_pos hδ)).mpr
      have habs := le_abs_self (energy (p n) (fun j ↦ fitB n ω j-B n ω j))
      rw [Real.norm_eq_abs] at h
      nlinarith
    have ha' : energy (p n) (A n ω)/M^2 ≤ 1/4 := by
      have h : ‖energy (p n) (A n ω)‖ ≤ K := by
        by_contra h
        exact hh (Or.inr (lt_of_not_ge h))
      apply (div_le_iff₀ (sq_pos_of_pos hM)).mpr
      have habs := le_abs_self (energy (p n) (A n ω))
      rw [Real.norm_eq_abs] at h
      nlinarith
    exact (not_lt_of_ge (quarter_good_mass (p n) (A n ω) (fitB n ω) (B n ω)
      (hp n) (hmass n) δ M hδ hM hb' he' ha')) hω
  calc
    _ ≤ P n ((Bad ∪ Err) ∪ Center) := measure_mono hsub
    _ ≤ (P n Bad+P n Err)+P n Center :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ < (ENNReal.ofReal (η/3)+ENNReal.ofReal (η/3))+ENNReal.ofReal (η/3) :=
      ENNReal.add_lt_add (ENNReal.add_lt_add hb hen) hcn
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end SlopeActivity
end ResidualProcesses
