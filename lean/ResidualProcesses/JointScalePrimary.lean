import ResidualProcesses.JointScaleIndex
import ResidualProcesses.EstimatedProcesses

/-! **Corollary `cor:data-driven-minp`(a), primary part**: the vector of primary
processes over finitely many scales converges jointly.

The written proof: "component tightness implies tightness of a finite product; the
stipulated joint finite-dimensional limits identify the joint law."  In the project's
formalisation of weak convergence (outer expectations of bounded continuous tests,
`OuterWeakConvergence.boundedUpperMean`), with candidate limits given as measurable tight
random elements whose finite-dimensional laws are the stipulated limits (exactly as the
first component `𝔾` of the joint limit in (E2) is formalised in `EstimatedProcesses`):

* `primary_joint_of_approximation`: deterministic finite approximation of every scale's
  process (the metric-free asymptotic tightness of `TightFiniteLimits`), a measurable joint
  candidate with tight scale components, and the joint finite-dimensional limits give
  joint convergence and joint tightness;
* `primary_joint`: the same from the per-scale outer weak limits themselves (to arbitrary
  tight measurable limits, as supplied by the per-scale theorems); in addition each scale
  component of the joint limit has the law of the per-scale limit;
* `estimated_joint_of_oracle_limits`: the (E2)-form instance.  Per-scale oracle limits,
  per-scale (E1)–(E4) remainders and the joint version of (E2) across scales give the joint
  limit of the vector of fitted processes, by `EstimatedProcesses.estimated_of_oracle_limit`
  on the joint index;
* `vector_of_joint`: the same limits restated for the vector `(Ŵ_j)_j` in `J → ℓ^∞(I)`. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace JointScalePrimary

open BoundedProcesses TightFiniteLimits PrimaryCorrection StochasticBounds OuterWeakConvergence
open JointScaleIndex JointScaleIndex.JointIndex

/-- Outer expectations of a continuous image are outer expectations of the composed test. -/
theorem boundedUpperMean_comp {Ω S T : Type*} [MeasurableSpace Ω] [TopologicalSpace S]
    [TopologicalSpace T] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → S) (Φ : S → T)
    (hΦ : Continuous Φ) (f : BoundedContinuousFunction T ℝ) :
    boundedUpperMean μ (fun ω ↦ Φ (X ω)) f =
      boundedUpperMean μ X (f.compContinuous ⟨Φ, hΦ⟩) := by
  rw [bounded_upper_mean_valid_shift μ X (f.compContinuous ⟨Φ, hΦ⟩) (M := ‖f‖) (fun ω ↦ by
    have h := f.neg_norm_le_apply (Φ (X ω))
    change 0 ≤ f (Φ (X ω)) + ‖f‖
    linarith)]
  rfl

section Abstract

variable {Ω Ω' I J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Nonempty I]
  [Fintype J] [Nonempty J]
  [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
  [MeasurableSpace (BoundedPath (JointIndex J I))] [BorelSpace (BoundedPath (JointIndex J I))]

omit [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)] in
/-- **Joint primary convergence from component finite approximation.**  If every scale's
process admits deterministic finite approximation and the joint process has the
finite-dimensional limits of a measurable joint candidate whose scale components are tight,
then the joint law of the candidate is tight and the joint process converges to it. -/
theorem primary_joint_of_approximation [MeasurableSpace (BoundedPath I)]
    [BorelSpace (BoundedPath I)]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : ℕ → Ω → BoundedPath (JointIndex J I)) (hX : ∀ n p, Measurable (fun ω ↦ X n ω p))
    (happrox : ∀ j, FiniteApproximation P (fun n ω ↦ slice j (X n ω)))
    (Y : Ω' → BoundedPath (JointIndex J I)) (hY : Measurable Y)
    (htY : ∀ j, IsTightMeasureSet {Q.map (fun ω ↦ slice j (Y ω))})
    (hfdd : ∀ S : Finset (JointIndex J I), TendstoInDistribution
      (fun n ω (s : S) ↦ X n ω s.val) atTop (fun ω (s : S) ↦ Y ω s.val) P Q) :
    IsTightMeasureSet {Q.map Y} ∧
      ∀ f : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
        Tendsto (fun n ↦ boundedUpperMean (P n) (X n) f) atTop (𝓝 (∫ ω, f (Y ω) ∂Q)) := by
  have htight := tight_of_slices Q Y hY htY
  exact ⟨htight, functional_limit_of_finite_approximation P Q X Y hX hY htight
    (finiteApproximation_of_slices P X happrox) hfdd⟩

/-- **Corollary `cor:data-driven-minp`(a), primary processes, abstract form.**  Let the
process `X_j` of every scale converge, in the outer weak sense, to a tight measurable limit
`Y₀_j` (as given by the per-scale theorems).  Let `Y` be a measurable joint candidate on the
joint index, with tight scale components, whose finite-dimensional laws are the joint
finite-dimensional limits of the processes across scales.  Then:
the joint law of `Y` is tight; the vector of processes, as one joint path, converges in the
outer weak sense to `Y`; and each scale component of `Y` has the law of `Y₀_j`. -/
theorem primary_joint {Ω₀ : J → Type*} [∀ j, MeasurableSpace (Ω₀ j)]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Q₀ : (j : J) → Measure (Ω₀ j)) [∀ j, IsProbabilityMeasure (Q₀ j)]
    (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : J → ℕ → Ω → BoundedPath I) (hX : ∀ j n s, Measurable (fun ω ↦ X j n ω s))
    (Y₀ : (j : J) → Ω₀ j → BoundedPath I) (hY₀ : ∀ j, Measurable (Y₀ j))
    (htY₀ : ∀ j, IsTightMeasureSet {(Q₀ j).map (Y₀ j)})
    (hlim : ∀ j (f : BoundedContinuousFunction (BoundedPath I) ℝ),
      Tendsto (fun n ↦ boundedUpperMean (P n) (X j n) f) atTop (𝓝 (∫ x, f (Y₀ j x) ∂(Q₀ j))))
    (Y : Ω' → BoundedPath (JointIndex J I)) (hY : Measurable Y)
    (htY : ∀ j, IsTightMeasureSet {Q.map (fun ω ↦ slice j (Y ω))})
    (hfdd : ∀ S : Finset (JointIndex J I), TendstoInDistribution
      (fun n ω (s : S) ↦ X (scale s.val) n ω (point s.val)) atTop
      (fun ω (s : S) ↦ Y ω s.val) P Q) :
    IsTightMeasureSet {Q.map Y} ∧
      (∀ f : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
        Tendsto (fun n ↦ boundedUpperMean (P n) (fun ω ↦ join (fun j ↦ X j n ω)) f) atTop
          (𝓝 (∫ ω, f (Y ω) ∂Q))) ∧
      ∀ j, Q.map (fun ω ↦ slice j (Y ω)) = (Q₀ j).map (Y₀ j) := by
  have happrox (j : J) : FiniteApproximation P
      (fun n ω ↦ slice j (join (fun j ↦ X j n ω))) := by
    simp only [slice_join]
    exact OuterApproximation.finite_approximation_of_outer_limit P (Q₀ j) (X j) (Y₀ j) (hY₀ j)
      (htY₀ j) (hlim j)
  obtain ⟨htight, hjoint⟩ := primary_joint_of_approximation P Q
    (fun n ω ↦ join (fun j ↦ X j n ω)) (fun n p ↦ join_coord_measurable _ (fun j s ↦ hX j n s) p)
    happrox Y hY htY hfdd
  refine ⟨htight, hjoint, fun j ↦ ?_⟩
  -- identification of the scale components
  have hslice (f : BoundedContinuousFunction (BoundedPath I) ℝ) :
      Tendsto (fun n ↦ boundedUpperMean (P n) (X j n) f) atTop
        (𝓝 (∫ ω, f (slice j (Y ω)) ∂Q)) := by
    have h := hjoint (f.compContinuous ⟨slice j, slice_continuous j⟩)
    have heq (n : ℕ) : boundedUpperMean (P n) (X j n) f =
        boundedUpperMean (P n) (fun ω ↦ join (fun j ↦ X j n ω))
          (f.compContinuous ⟨slice j, slice_continuous j⟩) := by
      rw [← boundedUpperMean_comp]
      simp only [slice_join]
    simp only [heq]
    exact h
  have hYj : Measurable (fun ω ↦ slice j (Y ω)) := (slice_continuous j).measurable.comp hY
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hYj.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map (hY₀ j).aemeasurable f.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique (hslice f) (hlim j f)

end Abstract

section Vector

variable {Ω Ω' I J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype J]

/-- The vector of slices of a joint path. -/
noncomputable def split (x : BoundedPath (JointIndex J I)) : J → BoundedPath I :=
  fun j ↦ slice j x

omit [Fintype J] in
theorem split_continuous : Continuous (split (J := J) (I := I)) :=
  continuous_pi (fun j ↦ slice_continuous j)

theorem split_join (x : J → BoundedPath I) : split (join x) = x := by
  funext j
  exact slice_join x j

/-- **The vector form.**  Joint convergence of the assembled path is joint convergence of the
vector `(X_j)_j` in `J → ℓ^∞(I)` with the maximum of the supremum norms, to the vector of
slices of the joint limit. -/
theorem vector_of_joint (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Ω') (X : J → ℕ → Ω → BoundedPath I) (Y : Ω' → BoundedPath (JointIndex J I))
    (h : ∀ f : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
      Tendsto (fun n ↦ boundedUpperMean (P n) (fun ω ↦ join (fun j ↦ X j n ω)) f) atTop
        (𝓝 (∫ ω, f (Y ω) ∂Q))) :
    ∀ f : BoundedContinuousFunction (J → BoundedPath I) ℝ,
      Tendsto (fun n ↦ boundedUpperMean (P n) (fun ω j ↦ X j n ω) f) atTop
        (𝓝 (∫ ω, f (split (Y ω)) ∂Q)) := by
  intro f
  have heq (n : ℕ) : boundedUpperMean (P n) (fun ω j ↦ X j n ω) f =
      boundedUpperMean (P n) (fun ω ↦ join (fun j ↦ X j n ω))
        (f.compContinuous ⟨split, split_continuous⟩) := by
    rw [← boundedUpperMean_comp]
    simp only [split_join]
  simp only [heq]
  exact h _

end Vector

section Estimated

variable {Ω Ω' I J q : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Nonempty I]
  [Fintype J] [Nonempty J] [Fintype q]
  [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
  [MeasurableSpace (q → BoundedPath I)] [BorelSpace (q → BoundedPath I)]
  [MeasurableSpace (BoundedPath (JointIndex J I))] [BorelSpace (BoundedPath (JointIndex J I))]
  [MeasurableSpace (q → BoundedPath (JointIndex J I))]
  [BorelSpace (q → BoundedPath (JointIndex J I))]

/-- **Corollary `cor:data-driven-minp`(a), primary processes, (E2) form.**  For every scale
`j` let the oracle process `W_j` converge to a tight measurable limit (as supplied by the
per-scale oracle theorems from (O2)–(O3)), let the fitted process satisfy the exact
plug-in decomposition `Ŵ_j = W_j − A_{n,j}ᵀ √n d_n + R_{ord,j} + R_{cov,j}` with the common
fixed-effect error `√n d_n`, and let (E1), the per-scale parts of (E2) and (E3)–(E4) hold.
Assume the joint version of (E2) across scales: the finite-dimensional laws of
`((W_j)_j, T_n, (A_{n,j})_j)` over finite sets of (scale, threshold) pairs converge to those
of a measurable joint candidate `(𝔾, T, A)` whose scale components are tight.

Then the vector of fitted processes, as one joint path, converges in the outer weak sense to
a tight measurable limit equal almost surely to `𝔾 − Aᵀ T`, and it is uniformly
approximated by `W − Aᵀ T_n`. -/
theorem estimated_joint_of_oracle_limits {Ω₀ : J → Type*} [∀ j, MeasurableSpace (Ω₀ j)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Q₀ : (j : J) → Measure (Ω₀ j)) [∀ j, IsProbabilityMeasure (Q₀ j)]
    (Q : Measure Ω') [IsProbabilityMeasure Q]
    (W fitted Rord Rcov : J → ℕ → Ω → BoundedPath I)
    (An : J → ℕ → Ω → q → BoundedPath I) (rootError T : ℕ → Ω → q → ℝ)
    (A : Ω → q → BoundedPath (JointIndex J I))
    (G : Ω' → BoundedPath (JointIndex J I)) (Alim : Ω' → q → BoundedPath (JointIndex J I))
    (Tlim : Ω' → q → ℝ)
    (Y₀ : (j : J) → Ω₀ j → BoundedPath I) (hY₀ : ∀ j, Measurable (Y₀ j))
    (htY₀ : ∀ j, IsTightMeasureSet {(Q₀ j).map (Y₀ j)})
    (hWY : ∀ j (f : BoundedContinuousFunction (BoundedPath I) ℝ),
      Tendsto (fun n ↦ boundedUpperMean P (W j n) f) atTop (𝓝 (∫ x, f (Y₀ j x) ∂(Q₀ j))))
    (hWm : ∀ j n s, Measurable (fun ω ↦ W j n ω s))
    (hAnm : ∀ j n i s, Measurable (fun ω ↦ An j n ω i s)) (hTm : ∀ n, Measurable (T n))
    (hA : Measurable A) (hG : Measurable G) (hAlim : Measurable Alim) (hTlim : Measurable Tlim)
    (htA : ∀ j, IsTightMeasureSet {P.map (fun ω i ↦ slice j (A ω i))})
    (htG : ∀ j, IsTightMeasureSet {Q.map (fun ω ↦ slice j (G ω))})
    (htAlim : ∀ j, IsTightMeasureSet {Q.map (fun ω i ↦ slice j (Alim ω i))})
    -- (E1)
    (hT : TendstoInDistribution T atTop Tlim (fun _ ↦ P) Q)
    (hroot : Small (fun _ ↦ P) (fun n ω ↦ rootError n ω - T n ω))
    -- (E2): per scale, and jointly across scales
    (hAn : ∀ j, Small (fun _ ↦ P) (fun n ω i ↦ An j n ω i - slice j (A ω i)))
    (hjoint : ∀ S : Finset (JointIndex J I), TendstoInDistribution
      (fun n ω ↦ ((fun s : S ↦ W (scale s.val) n ω (point s.val)), T n ω,
        (fun (s : S) i ↦ An (scale s.val) n ω i (point s.val)))) atTop
      (fun ω ↦ ((fun s : S ↦ G ω s.val), Tlim ω, (fun (s : S) i ↦ Alim ω i s.val)))
      (fun _ ↦ P) Q)
    -- (E3) and (E4), per scale
    (hord : ∀ j, Small (fun _ ↦ P) (Rord j)) (hcov : ∀ j, Small (fun _ ↦ P) (Rcov j))
    (hid : ∀ j n ω, fitted j n ω =
      W j n ω - correction (An j n ω) (rootError n ω) + Rord j n ω + Rcov j n ω) :
    ∃ Z : Ω' → BoundedPath (JointIndex J I),
      Measurable Z ∧ IsTightMeasureSet {Q.map Z} ∧
      Z =ᵐ[Q] (fun ω ↦ G ω - correction (Alim ω) (Tlim ω)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ε < dist (join (fun j ↦ fitted j n ω))
          (join (fun j ↦ W j n ω) - correction (A ω) (T n ω))}) atTop (𝓝 0)) ∧
      ∀ f : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
        Tendsto (fun n ↦ boundedUpperMean P (fun ω ↦ join (fun j ↦ fitted j n ω)) f) atTop
          (𝓝 (∫ ω, f (Z ω) ∂Q)) := by
  -- the joint oracle limit
  have hfddW (S : Finset (JointIndex J I)) : TendstoInDistribution
      (fun n ω (s : S) ↦ W (scale s.val) n ω (point s.val)) atTop
      (fun ω (s : S) ↦ G ω s.val) (fun _ ↦ P) Q :=
    (hjoint S).continuous_comp continuous_fst
  obtain ⟨htGj, hWlim, -⟩ := primary_joint (fun _ ↦ P) Q₀ Q W hWm Y₀ hY₀ htY₀ hWY G hG htG hfddW
  -- the joint coefficient and remainder conditions
  have hAn' : Small (fun _ ↦ P) (fun n ω ↦ (fun i ↦ join (fun j ↦ An j n ω i)) - A ω) := by
    apply small_vec_of_slices
    intro j
    simpa only [Pi.sub_apply, slice_sub, slice_join] using hAn j
  have hord' : Small (fun _ ↦ P) (fun n ω ↦ join (fun j ↦ Rord j n ω)) :=
    small_of_slices _ _ (fun j ↦ by simpa only [slice_join] using hord j)
  have hcov' : Small (fun _ ↦ P) (fun n ω ↦ join (fun j ↦ Rcov j n ω)) :=
    small_of_slices _ _ (fun j ↦ by simpa only [slice_join] using hcov j)
  have hid' (n : ℕ) (ω : Ω) : join (fun j ↦ fitted j n ω) =
      join (fun j ↦ W j n ω) - correction (fun i ↦ join (fun j ↦ An j n ω i)) (rootError n ω) +
        join (fun j ↦ Rord j n ω) + join (fun j ↦ Rcov j n ω) := by
    ext p
    simp only [lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply, join_apply, hid,
      correction_apply]
  exact EstimatedProcesses.estimated_of_oracle_limit P Q Q
    (fun n ω ↦ join (fun j ↦ W j n ω)) (fun n ω ↦ join (fun j ↦ fitted j n ω))
    (fun n ω ↦ join (fun j ↦ Rord j n ω)) (fun n ω ↦ join (fun j ↦ Rcov j n ω))
    (fun n ω i ↦ join (fun j ↦ An j n ω i)) A rootError T G Alim Tlim G hG htGj hWlim
    (fun n p ↦ hWm (scale p) n (point p)) (fun n i p ↦ hAnm (scale p) n i (point p)) hTm
    hA hG hAlim hTlim (tight_vec_of_slices P A hA htA) htGj
    (tight_vec_of_slices Q Alim hAlim htAlim) hT hroot hAn' hjoint hord' hcov' hid'

end Estimated

end JointScalePrimary
end ResidualProcesses
