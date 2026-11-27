import ResidualProcesses.SmoothMatrices
import ResidualProcesses.LMMWhitenedFinite
import ResidualProcesses.ConditionalEventBounds

/-! The smooth F process uses the actual whitened residual. Its canonical
metric, Gaussian modulus and original-space probability bound are derived
from M2 and the continuous weights, without assuming independence. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped Real ENNReal

namespace ResidualProcesses
namespace SmoothWhitening

open SmoothWeights SmoothMatrices GeneralProjection GaussianMatrixTransforms RandomLMMKernels
open LMMOracle LMMWhitening RandomLMMWhitening MatrixMeasurability

noncomputable def metric {n : ℕ} (w : Weight) (u : Fin n → ℝ) (s t : ℝ) : ℝ :=
  dist (coefficient w u (ContinuousLinearMap.id ℝ _) s)
    (coefficient w u (ContinuousLinearMap.id ℝ _) t)

theorem metric_domination {n : ℕ} (w : Weight) (u : Fin n → ℝ) (s t : ℝ) :
    (metric w u s t)^2 ≤ |mean w u s-mean w u t| :=
  universal_smooth_modulus w u (ContinuousLinearMap.id ℝ _) (fun _ ↦ rfl) (fun _ _ ↦ rfl) s t

theorem metric_continuous {n : ℕ} (w : Weight) (u : Fin n → ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ metric w u p.1 p.2) :=
  ((coefficient_continuous w u (ContinuousLinearMap.id ℝ _)).comp continuous_fst).dist
    ((coefficient_continuous w u (ContinuousLinearMap.id ℝ _)).comp continuous_snd)

theorem id_coefficient_measurable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (w : Weight) (u : Ω → Fin n → ℝ) (hu : Measurable u) (t : ℝ) :
    Measurable (fun ω ↦ coefficient w (u ω) (ContinuousLinearMap.id ℝ _) t) := by
  have hv : Measurable (fun ω ↦ vector w (u ω) t) :=
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval (fun i ↦
      w.continuous.measurable.comp (((measurable_pi_apply i).comp hu).sub_const t)))
  exact hv.const_smul ((Real.sqrt (n:ℝ))⁻¹)

theorem modulus_measurable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (w : Weight) (u z : Ω → Fin n → ℝ) (hu : Measurable u) (hz : Measurable z) (r b : ℝ) :
    MeasurableSet {ω | ∃ s t, metric w (u ω) s t < r ∧
      b < |process w (u ω) (z ω) s-process w (u ω) (z ω) t|} :=
  ContinuousModulus.strict_modulus_measurable _ _
    (fun s t ↦ (id_coefficient_measurable w u hu s).dist (id_coefficient_measurable w u hu t))
    (process_measurable w u z hu hz) (fun ω ↦ metric_continuous w (u ω))
    (fun ω ↦ process_continuous w (u ω) (z ω)) r b

theorem process_linear {n : ℕ} (w : Weight) (u x : Fin n → ℝ) (t : ℝ) :
    process w u x t = GaussianLinear.linearProcess
      (coefficient w u (ContinuousLinearMap.id ℝ _)) (fun i z ↦ z i) t x := by
  simp only [process,GaussianLinear.linearProcess,coefficient,ContinuousLinearMap.id_apply,
    PiLp.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  rfl

theorem standard_smooth_modulus {n : ℕ} (w : Weight) (u : Fin n → ℝ) (K : ℕ) :
    standardNormalLaw (Fin n) {z | ∃ s t, metric w u s t < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K < |process w u z s-process w u z t|} ≤
        ENNReal.ofReal (60/(2:ℝ)^K) := by
  apply ContinuousModulus.continuous_gaussian_modulus _ (mean w u) (mean_bounds w u)
    (metric w u) (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_comm _ _)
    (fun _ _ _ ↦ dist_triangle _ _ _) (metric_domination w u) (metric_continuous w u)
    _ (fun z ↦ process_continuous w u z) ?_ K
  intro s t
  simp_rw [process_linear]
  exact GaussianLinear.linear_increment_subgaussian _ (standard_normal_independent (Fin n))
    standard_normal_coordinate_law (coefficient w u (ContinuousLinearMap.id ℝ _)) s t

theorem original_whitened_smooth_modulus
    {Ω E κ : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype κ] [DecidableEq κ]
    {n : ℕ} (w : Weight) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → E) (R : Ω → Fin n → ℝ) (hmD : Measurable D) (hmR : Measurable R)
    (G : E → Matrix (Fin n) κ ℝ) (Λ : E → Matrix κ κ ℝ)
    (σ : E → ℝ) (μ : E → Fin n → ℝ)
    (hG : Measurable G) (hΛ : Measurable Λ) (hσ : Measurable σ) (hμ : Measurable μ)
    (hmodel : ∀ᵐ e ∂P.map D, (Λ e).PosSemidef ∧ σ e ≠ 0 ∧
      HasGaussianLaw id (condDistrib R D P e) ∧
      (∀ i, (∫ r : Fin n → ℝ, r i ∂condDistrib R D P e) = 0) ∧
      covarianceMatrix id (condDistrib R D P e) = (σ e)^2 • relativeCovariance (G e) (Λ e))
    (K : ℕ) :
    let Z := fun ω ↦ ((σ (D ω))⁻¹ • whitening (G (D ω)) (Λ (D ω))) *ᵥ R ω
    P {ω | ∃ s t, metric w (μ (D ω)) s t < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K <
        |process w (μ (D ω)) (Z ω) s-process w (μ (D ω)) (Z ω) t|} ≤
          ENNReal.ofReal (60/(2:ℝ)^K) := by
  intro Z
  have hk : (P.map (fun ω ↦ (D ω,R ω))).IsCondKernel (condDistrib R D P) := by
    refine ⟨?_⟩
    rw [Measure.fst_map_prodMk hmD hmR]
    exact compProd_map_condDistrib hmD.aemeasurable hmR.aemeasurable
  let V : E × (Fin n → ℝ) → Fin n → ℝ :=
    fun p ↦ ((σ p.1)⁻¹ • whitening (G p.1) (Λ p.1)) *ᵥ p.2
  have hV : Measurable V := whitened_marks_measurable G Λ σ Prod.snd
    hG hΛ hσ measurable_snd
  let A : Set (E × (Fin n → ℝ)) := {p | ∃ s t, metric w (μ p.1) s t < 1/(2:ℝ)^K ∧
    (96*(K:ℝ)+160)/(2:ℝ)^K < |process w (μ p.1) (V p) s-process w (μ p.1) (V p) t|}
  have hmu : Measurable (fun p : E × (Fin n → ℝ) ↦ μ p.1) := hμ.comp measurable_fst
  have hmA : MeasurableSet A := modulus_measurable w (fun p : E × (Fin n → ℝ) ↦ μ p.1) V
    hmu hV (1/(2:ℝ)^K) ((96*(K:ℝ)+160)/(2:ℝ)^K)
  apply ConditionalEventBounds.original_event_bound P D R hmD hmR (condDistrib R D P) hk A hmA _
  filter_upwards [hmodel] with e he
  obtain ⟨hΛe,hσe,hRe,hmeane,hcove⟩ := he
  have hl := whitened_standard_normal_law id measurable_id hRe hmeane
    (G e) (Λ e) hΛe (σ e) hσe hcove (fun i (z : Fin n → ℝ) ↦ z i)
    (fun i ↦ measurable_pi_apply i) (standard_normal_independent (Fin n)) standard_normal_coordinate_law
  have hB : MeasurableSet {z : Fin n → ℝ | ∃ s t, metric w (μ e) s t < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K < |process w (μ e) z s-process w (μ e) z t|} :=
    modulus_measurable w (fun _ ↦ μ e) id measurable_const measurable_id
      (1/(2:ℝ)^K) ((96*(K:ℝ)+160)/(2:ℝ)^K)
  have heq := hl.measure_mem_eq hB
  exact heq.trans_le (standard_smooth_modulus w (μ e) K)

end SmoothWhitening
end ResidualProcesses
