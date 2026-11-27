import Paper0.ProjectedConsistency

/-! Theorem 10 for Gaussian draws and rotations from the actual fitted
orderings. The same argument applies to a threshold continuum or a grid. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal
namespace P0.OrderedPower
open ResidualProcesses BoundedProcesses ProjectedLikelihood RandomLMMKernels
  GaussianSubspaces OrderedGaussianBound TildeCalibration ProjectedConsistency
variable {Ω J T : Type*} [MeasurableSpace Ω] [Fintype J]

theorem ks (P : Measure Ω) [IsProbabilityMeasure P] (N k : ℕ → ℕ)
    (W : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (w : (n : ℕ) → Ω → J × T → Fin (N n) → ℝ) (hw : ∀ n x t i, 0≤w n x t i ∧ w n x t i≤1)
    (order : ∀ n, Ω → J → Fin (N n) ≃ Fin (N n)) (sort : ∀ n x j t, Antitone (w n x (j,t) ∘ order n x j))
    (rank : ∀ᶠ n in atTop, 0<noiseDimension (W n) (noFixed (N n))) (rotation : Bool)
    (large : Tendsto N atTop atTop)
    (obs oracle : ℕ → Ω → BoundedPath (J × T)) (mean : ℕ → Ω → J × T → ℝ) (tn : ℕ → Ω → J × T)
    (c : ℝ) (hc : 0<c)
    (P1 : Tendsto (fun n ↦ P {x | |mean n x (tn n x)| < c}) atTop (𝓝 0))
    (P2 : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < |oracle n x (tn n x)/Real.sqrt (N n)-mean n x (tn n x)|}) atTop (𝓝 0))
    (P3 : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < ‖obs n x-oracle n x‖/Real.sqrt (N n)}) atTop (𝓝 0))
    (mo : ∀ n, Measurable fun x ↦ ‖obs n x‖)
    (ms : ∀ n, Measurable fun z : Ω × (Fin (N n) → ℝ) ↦ ‖paths (w n z.1) (hw n z.1) (marks rotation (W n) z.2)‖)
    (B : ℕ) (α : ℝ) (hα : 1≤α*((B:ℝ)+1)) :
    let S := fun n x a ↦ ‖paths (w n x) (hw n x) (marks rotation (W n) a)‖
    (∀ ε>0, Tendsto (fun n ↦ P {x | ENNReal.ofReal ε < standardNormalLaw (Fin (N n)) {a | ‖obs n x‖≤S n x a}}) atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N n)))))
      {z | α < Consistency.mcPValue B ‖obs n z.1‖ (S n z.1) z.2}) atTop (𝓝 0) := by
  intro S
  let a n := (c/2)*Real.sqrt (N n)
  let C := 2*(Fintype.card J:ℝ)/(c/2)^2
  let rate n := C/(N n)
  have cv : Tendsto rate atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp large)
  apply power P (fun n ↦ standardNormalLaw (Fin (N n))) obs
    (fun n x z ↦ paths (w n x) (hw n x) (marks rotation (W n) z)) mo ms a (fun n _ ↦ rate n)
    (Consistency.primary_statistic_diverges P N obs oracle mean tn c hc P1 P2 P3) _ _ B α hα
  · intro ε he
    apply tendsto_congr' _ |>.mpr tendsto_const_nhds
    filter_upwards [cv.eventually (gt_mem_nhds he)] with n hn
    simp [not_lt_of_ge hn.le]
  · filter_upwards [rank,large.eventually (eventually_gt_atTop 0)] with n hr hn
    intro x
    have h := tail (w n x) (hw n x) (W n) hr (order n x) (sort n x) rotation (a:=a n)
      (mul_pos (half_pos hc) (Real.sqrt_pos.mpr (by exact_mod_cast hn)))
    apply h.trans_eq
    simp only [a,rate,C,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_div]
end P0.OrderedPower
