import Paper0.GridRootReplacement
import ResidualProcesses.JointScaleStatistics

/-! Proposition S27 for root CvM on the fitted grid. All columns are
slices of one primary path and one secondary path. The grid can be
computed from the same observations as the marks. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace P0.JointGridRanks
open ResidualProcesses BoundedProcesses OuterWeakConvergence JointScaleIndex JointScalePrimary JointScaleStatistics
  MeasureCramerVonMises
variable {I J Ω A : Type*} [PseudoMetricSpace I] [MeasurableSpace I] [OpensMeasurableSpace I]
  [Fintype J] [Nonempty J] [MeasurableSpace Ω] [MeasurableSpace A]
  [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
  [MeasurableSpace (BoundedPath (JointIndex J I))] [BorelSpace (BoundedPath (JointIndex J I))]
  {D : ℕ → Type*} [∀ n,MeasurableSpace (D n)]

theorem roots (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : ∀ n, Measure (D n)) [∀ n, IsProbabilityMeasure (ν n)] (Q : ProbabilityMeasure I)
    (grid : ℕ → Ω → ProbabilityMeasure I)
    (integration : ∀ η ρ : ℝ, 0<η → 0<ρ → Tendsto (fun n ↦ P {z | ¬goodEvent Q η ρ (grid n z)}) atTop (𝓝 0))
    (Y : A → BoundedPath (JointIndex J I)) (my : Measurable Y)
    (tight : ∀ j, IsTightMeasureSet {μ.map (fun x ↦ slice j (Y x))})
    (uc : ∀ j, ∀ᵐ x ∂μ, UniformContinuous (fun t ↦ slice j (Y x) t))
    (X : ℕ → Ω → BoundedPath (JointIndex J I)) (Z : (n : ℕ) → Ω → D n → BoundedPath (JointIndex J I))
    (mz : ∀ n z, Measurable (Z n z))
    (prim : ∀ f : BoundedPath (JointIndex J I) →ᵇ ℝ, Tendsto (fun n ↦ boundedUpperMean P (X n) f) atTop (𝓝 (∫ x,f (Y x) ∂μ)))
    (sec : ∀ ε>0, Tendsto (fun n ↦ P {z | ∃ f : BoundedPath (JointIndex J I) →ᵇ ℝ, LipschitzWith 1 f ∧
      (∀ w, |f w|≤1) ∧ ε < |(∫ a, f (Z n z a) ∂ν n)-∫ x,f (Y x) ∂μ|}) atTop (𝓝 0))
    (mx : ∀ n, Measurable (fun z j ↦ GridRoot.stat Q (slice j (X n z))))
    (mf : ∀ n, Measurable (fun z j ↦ GridRoot.stat (grid n z) (slice j (X n z))))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n,IsMarkovKernel (L n)]
    (ref : ∀ n z, L n z=(ν n).map (fun a j ↦ GridRoot.stat (grid n z) (slice j (Z n z a))))
    (cdf : ∀ j, Continuous (PValues.cdfReal
      ((μ.map (fun x i ↦ GridRoot.stat Q (slice i (Y x)))).map (fun w ↦ w j)))) {α : ℝ} (ha : 0<α) (ha' : α<1) :
    let rate := fun n B ↦ (P ⊗ₘ VectorReferenceKernel.rows (L n) B).real
      {z | ScaleRankLaw.pvalue B ((fun j ↦ GridRoot.stat (grid n z.1) (slice j (X n z.1))),z.2)≤α}
    (∀ B : ℕ, ∃ p : ℝ, Tendsto (fun n ↦ rate n B) atTop (𝓝 p) ∧
      max 0 ((⌊α*(B+1:ℕ)⌋₊:ℝ)+1-Fintype.card J)/(B+1:ℕ)≤p ∧ p≤(⌊α*(B+1:ℕ)⌋₊:ℝ)/(B+1:ℕ)) ∧
    ∀ B : ℕ → ℕ, Tendsto B atTop atTop → Tendsto (fun n ↦ rate n (B n)) atTop (𝓝 α) := by
  intro rate
  let Φ : J → BoundedPath I → ℝ := fun _ ↦ GridRoot.stat Q
  let Tp := fun n (z : Ω) (j : J) ↦ GridRoot.stat (grid n z) (slice j (X n z))
  let Ts := fun n (z : Ω) (a : D n) (j : J) ↦ GridRoot.stat (grid n z) (slice j (Z n z a))
  have ep j := GridRootReplacement.primary P μ (fun x ↦ slice j (Y x)) ((slice_continuous j).measurable.comp my)
    (tight j) (uc j) Q grid integration (fun n z ↦ slice j (X n z)) (fun f ↦ by
      have h := prim (f.compContinuous ⟨slice j,slice_continuous j⟩)
      have e n : boundedUpperMean P (fun z ↦ slice j (X n z)) f =
          boundedUpperMean P (X n) (f.compContinuous ⟨slice j,slice_continuous j⟩) :=
        boundedUpperMean_comp P (X n) (slice j) (slice_continuous j) f
      simp_rw [e]; exact h)
  have es j := GridRootReplacement.secondary P μ (fun x ↦ slice j (Y x)) ((slice_continuous j).measurable.comp my)
    (tight j) (uc j) Q grid integration ν (fun n z a ↦ slice j (Z n z a)) (fun n z ↦ (slice_continuous j).measurable.comp (mz n z)) (fun ε he ↦ by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (sec ε he) (fun _ ↦ zero_le) (fun n ↦ measure_mono ?_)
      rintro z ⟨f,hf,b,err⟩
      refine ⟨f.compContinuous ⟨slice j,slice_continuous j⟩,?_,fun w ↦ b _,err⟩
      have hl : LipschitzWith 1 (slice (I:=I) j) := LipschitzWith.mk_one (dist_slice_le j)
      change LipschitzWith 1 (f ∘ slice j); simpa only [mul_one] using hf.comp hl)
  have ms n z : Measurable (Ts n z) := Measurable.of_eval (fun j ↦
    (GridRoot.lipschitz _).continuous.measurable.comp ((slice_continuous j).measurable.comp (mz n z)))
  constructor
  · intro B
    obtain ⟨h,lo,hi⟩ := minp_fixed_implemented (fun _ ↦ P) ν μ X Z mz Y my prim sec Φ (fun _ ↦ GridRoot.lipschitz Q)
      mx Tp mf Ts ms ep es L ref cdf B ha ha'
    exact ⟨_,h,lo,hi⟩
  · intro B hb
    exact minp_growing_implemented (fun _ ↦ P) ν μ X Z mz Y my prim sec Φ (fun _ ↦ GridRoot.lipschitz Q)
      mx Tp mf Ts ms ep es L ref cdf B hb ha ha'
end P0.JointGridRanks
