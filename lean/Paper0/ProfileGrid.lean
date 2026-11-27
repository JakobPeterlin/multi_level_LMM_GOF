import Paper0.RepeatedLayout
import Paper0.ProfileRanks

/-! The fitted grid for a complete profile. Empirical percentiles are taken
on the entire observation vector; equal observations and arbitrary intercept
shifts are allowed. The same fitted slope and scale serve every draw. -/
open Matrix MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal
namespace P0.ProfileGrid
open ResidualProcesses GeneralProjection
variable {G D L : Type*} [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D]
    [Fintype L] [DecidableEq L] {n : ℕ}

inductive Column where
  | indicator
  | relative (c : ℝ) (smooth : ℝ → ℝ)

noncomputable def weight (col : Column) (span x t : ℝ) : ℝ :=
  match col with
  | .indicator => if x≤t then 1 else 0
  | .relative c smooth => smooth ((c/span)*(x-t))

noncomputable def span (lo hi : EmpiricalPercentile.Rule n) (x : Fin n → ℝ) :=
  EmpiricalPercentile.value hi x - EmpiricalPercentile.value lo x

theorem weight_affine (col : Column) (lo hi : EmpiricalPercentile.Rule n)
    (x : Fin n → ℝ) (s t a b : ℝ) (hb : 0<b) :
    weight col (span lo hi (fun i ↦ a+b*x i)) (a+b*s) (a+b*t) =
      weight col (span lo hi x) s t := by
  have h := EmpiricalPercentile.span_affine lo hi x a b hb.le
  change span lo hi (fun i ↦ a+b*x i)=b*span lo hi x at h
  cases col with
  | indicator => simp [weight,ProfileFit.indicator_order _ _ _ _ hb]
  | relative c smooth => rw [weight,weight,h]; exact ProfileFit.relative_weight _ _ _ _ _ _ _ hb

theorem fitted_score (index : Fin n → D) (lo hi : EmpiricalPercentile.Rule n)
    (x : D → ℝ) (load : G → L → ℝ) (b₀ b₁ : ℝ) (hs : 0<b₁)
    (coef : Bool ⊕ L → ℝ) (u : G × D → ℝ) (col : Column) (k : D) (g : G) :
    let R := residualMatrix (RepeatedLayout.design x load)
    let fitted := fun d ↦ b₀+b₁*x d
    let r := span lo hi (fitted ∘ index)
    (∑ h, (R *ᵥ (fun p ↦ weight col r (fitted p.2) (fitted k))) (g,h) *
      (R *ᵥ (RepeatedLayout.design x load *ᵥ coef + u)) (g,h)) =
      ∑ h, RepeatedLayout.contrast x (fun d ↦ weight col (span lo hi (x ∘ index)) (x d) (x k)) h*u (g,h) := by
  dsimp only
  simp_rw [show ∀ d, weight col (span lo hi ((fun d ↦ b₀+b₁*x d) ∘ index)) (b₀+b₁*x d) (b₀+b₁*x k) =
      weight col (span lo hi (x ∘ index)) (x d) (x k) from
    fun d ↦ weight_affine col lo hi (x ∘ index) (x d) (x k) b₀ b₁ hs]
  exact RepeatedLayout.observed x (fun d ↦ weight col (span lo hi (x ∘ index)) (x d) (x k)) load coef u g

/-- The actual minimum-p value stays fixed under common positive
rescaling of the observed statistic and every secondary statistic. -/
theorem scaled_pvalue {J : Type*} [Fintype J] [Nonempty J] (B : ℕ) (p : J → ℝ)
    (draw : Fin B → J → ℝ) (a : ℝ) (ha : 0<a) :
    ScaleRankLaw.pvalue B (fun j ↦ a*p j,fun b j ↦ a*draw b j) =
      ScaleRankLaw.pvalue B (p,draw) := by
  unfold ScaleRankLaw.pvalue
  have eq : ScaleRankStability.array B (fun j ↦ a*p j) (fun b j ↦ a*draw b j) =
      fun i j ↦ a*ScaleRankStability.array B p draw i j := by
    funext i j; refine Fin.cases ?_ (fun b ↦ ?_) i <;> rfl
  rw [eq]
  simp_rw [show FiniteRankCalibration.scaleScore (fun i j ↦ a*ScaleRankStability.array B p draw i j) =
    FiniteRankCalibration.scaleScore (ScaleRankStability.array B p draw) from
    funext (ProfileScores.scale_rank _ a ha)]

/-- One event in the data controls the entire experiment for any number
of draws. Its probability enters once even when B grows. -/
theorem rank_error {Ω Δ : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : Measure (Ω × Δ)) [IsProbabilityMeasure M]
    (marginal : M.map Prod.fst=P) (bad : Set Ω) (F H : Set (Ω × Δ))
    (agree : ∀ z, z.1 ∉ bad → (z ∈ F ↔ z ∈ H)) :
    |M.real F-M.real H| ≤ P.real bad := by
  let A : Set (Ω × Δ) := Prod.fst ⁻¹' bad
  have hA : M.real A ≤ P.real bad := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [← marginal]; exact Measure.le_map_apply measurable_fst.aemeasurable _
  have bound {E D : Set (Ω × Δ)} (inc : E ⊆ D ∪ A) : M.real E ≤ M.real D+P.real bad :=
    (measureReal_mono inc).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hA))
  have h1 : M.real F ≤ M.real H+P.real bad := bound (fun z hz ↦ by
    by_cases h : z.1 ∈ bad; exact Or.inr h; exact Or.inl ((agree z h).mp hz))
  have h2 : M.real H ≤ M.real F+P.real bad := bound (fun z hz ↦ by
    by_cases h : z.1 ∈ bad; exact Or.inr h; exact Or.inl ((agree z h).mpr hz))
  rw [abs_le]; constructor <;> linarith

end P0.ProfileGrid
