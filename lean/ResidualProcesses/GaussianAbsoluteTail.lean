import ResidualProcesses.GaussianRankVariance
import ResidualProcesses.GaussianCDF

/-! Normal absolute-value tail and quantile identities used to evaluate
omitted-slope rejection probabilities. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
set_option autoImplicit false
namespace ResidualProcesses
namespace GaussianAbsoluteTail

/-- Symmetry gives the usual two-sided normal tail, without an assumed
formula for the absolute-value distribution. -/
theorem open_tail (v : ℝ≥0) (x : ℝ) (hx : 0 ≤ x) :
    ((gaussianReal 0 v).map abs).real (Ioi x)=2*(1-cdf (gaussianReal 0 v) x) := by
  have hsym : (gaussianReal 0 v).real (Iio (-x))=(gaussianReal 0 v).real (Ioi x) := by
    have hl : HasLaw (fun z : ℝ ↦ -z) (gaussianReal 0 v) (gaussianReal 0 v) :=
      ⟨measurable_neg.aemeasurable,by simpa using (gaussianReal_map_neg (μ := 0) (v := v))⟩
    have hh := hl.measureReal_eq (p := fun z : ℝ ↦ z < -x) measurableSet_Iio
    have he : {z : ℝ | -z < -x}=Ioi x := by ext z; simp
    rw [he] at hh
    exact hh.symm
  have he : abs ⁻¹' Ioi x=Iio (-x) ∪ Ioi x := by
    ext z
    simp only [mem_preimage,mem_Ioi,mem_union,mem_Iio,lt_abs]
    constructor <;> intro h <;> rcases h with h | h
    · exact Or.inr h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl h
  have hd : Disjoint (Iio (-x)) (Ioi x) := by
    apply disjoint_left.mpr
    intro z hz hz'
    simp only [mem_Iio,mem_Ioi] at hz hz'
    linarith
  rw [measureReal_def,Measure.map_apply measurable_abs measurableSet_Ioi,← measureReal_def,he,
    measureReal_union hd measurableSet_Ioi,hsym]
  have hc : (gaussianReal 0 v).real (Ioi x)=1-cdf (gaussianReal 0 v) x := by
    rw [show Ioi x=(Iic x)ᶜ by ext z; simp,measureReal_compl measurableSet_Iic,probReal_univ,cdf_eq_real]
  rw [hc]
  ring

/-- Closed and open absolute Gaussian tails coincide for positive variance. -/
theorem closed_tail (v : ℝ≥0) (hv : v≠0) (x : ℝ) (hx : 0 ≤ x) :
    ((gaussianReal 0 v).map abs).real (Ici x)=2*(1-cdf (gaussianReal 0 v) x) := by
  letI := GaussianRankVariance.absolute_atomless v hv
  rw [← measureReal_congr (Ioi_ae_eq_Ici (μ := (gaussianReal 0 v).map abs))]
  exact open_tail v x hx

/-- The tail is exactly one at every nonpositive argument. -/
theorem nonpositive_tail (v : ℝ≥0) (x : ℝ) (hx : x ≤ 0) :
    ((gaussianReal 0 v).map abs).real (Ici x)=1 := by
  rw [measureReal_def,Measure.map_apply measurable_abs measurableSet_Ici]
  have he : abs ⁻¹' Ici x=univ := by
    ext z
    simp only [mem_preimage,mem_Ici,mem_univ,iff_true]
    exact hx.trans (abs_nonneg z)
  rw [he,measure_univ]
  simp

/-- The upper standard-normal quantile used by a two-sided level-alpha test
exists and is strictly positive. -/
theorem quantile (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ q : ℝ, 0 < q ∧ cdf (gaussianReal 0 1) q=1-α/2 := by
  obtain ⟨q,hq⟩ := EmpiricalCDF.quantile_exists (cdf (gaussianReal 0 1))
    (GaussianCDF.continuous_gaussian_cdf 0 1 one_ne_zero)
    (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) (1-α/2) (by linarith) (by linarith)
  refine ⟨q,?_,hq⟩
  have hzero := closed_tail 1 one_ne_zero 0 le_rfl
  rw [nonpositive_tail 1 0 le_rfl] at hzero
  by_contra h
  have hle := (GaussianCDF.strictMono_gaussian_cdf 0 1 one_ne_zero).monotone (le_of_not_gt h)
  linarith
/-- The exact closed reference tail rejects precisely above the normal
quantile; nonpositive primary values are included in this identity. -/
theorem tail_lt (α q : ℝ) (hα1 : α < 1) (hq0 : 0 < q)
    (hq : cdf (gaussianReal 0 1) q=1-α/2) (x : ℝ) :
    ((gaussianReal 0 1).map abs).real (Ici x)<α ↔ q<x := by
  by_cases hx : x ≤ 0
  · rw [nonpositive_tail 1 x hx]
    constructor <;> intro h <;> linarith
  · rw [closed_tail 1 one_ne_zero x (le_of_not_ge hx)]
    have hs := GaussianCDF.strictMono_gaussian_cdf 0 1 one_ne_zero
    constructor
    · intro h
      apply hs.lt_iff_lt.mp
      linarith
    · intro h
      have hh := hs h
      linarith

/-- The boundary of the ideal tail rejection event is a single point. -/
theorem tail_eq (α q : ℝ) (hα1 : α < 1) (hq0 : 0 < q)
    (hq : cdf (gaussianReal 0 1) q=1-α/2) (x : ℝ) :
    ((gaussianReal 0 1).map abs).real (Ici x)=α ↔ x=q := by
  by_cases hx : x ≤ 0
  · rw [nonpositive_tail 1 x hx]
    constructor <;> intro h <;> linarith
  · rw [closed_tail 1 one_ne_zero x (le_of_not_ge hx)]
    constructor
    · intro h
      apply (GaussianCDF.strictMono_gaussian_cdf 0 1 one_ne_zero).injective
      linarith
    · intro h
      rw [h,hq]
      ring

/-- The boundary has zero mass under every nondegenerate Gaussian
absolute primary law, so dominated convergence applies to the rank test. -/
theorem boundary_null (v : ℝ≥0) (hv : v≠0) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∀ᵐ x ∂(gaussianReal 0 v).map abs,
      ((gaussianReal 0 1).map abs).real {z | x ≤ z} ≠ α := by
  letI := GaussianRankVariance.absolute_atomless v hv
  obtain ⟨q,hq0,hq⟩ := quantile α hα hα1
  apply ae_iff.mpr
  have he : {x : ℝ | ¬ ((gaussianReal 0 1).map abs).real {z | x ≤ z} ≠ α}={q} := by
    ext x
    simp only [mem_ofPred_eq,not_not,mem_singleton_iff]
    exact tail_eq α q hα1 hq0 hq x
  rw [he,measure_singleton]

/-- The ideal primary rejection probability is the stated two-sided tail
with the primary variance, evaluated at the standard-normal cutoff. -/
theorem ideal_probability (v : ℝ≥0) (α q : ℝ) (hα1 : α < 1) (hq0 : 0 < q)
    (hq : cdf (gaussianReal 0 1) q=1-α/2) :
    ((gaussianReal 0 v).map abs).real
      {x | ((gaussianReal 0 1).map abs).real {z | x ≤ z}<α}=2*(1-cdf (gaussianReal 0 v) q) := by
  have he : {x | ((gaussianReal 0 1).map abs).real {z | x ≤ z}<α}=Ioi q := by
    ext x
    exact tail_lt α q hα1 hq0 hq x
  rw [he]
  exact open_tail v q hq0.le

/-- Standardisation identifies the variance-v cdf with the standard cdf
at x/sqrt(v), derived from the actual Gaussian scaling law. -/
theorem standardized_cdf (v : ℝ≥0) (hv : v≠0) (x : ℝ) :
    cdf (gaussianReal 0 v) x=cdf (gaussianReal 0 1) (x/Real.sqrt v) := by
  have hvp : (0 : ℝ)<v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hvp
  have he : v / NNReal.mk ((Real.sqrt v)^2) (sq_nonneg _)=1 := by
    have hsq : NNReal.mk ((Real.sqrt v)^2) (sq_nonneg _)=v := by
      apply NNReal.eq
      exact Real.sq_sqrt hvp.le
    rw [hsq,div_self hv]
  have hl : HasLaw (fun z : ℝ ↦ z/Real.sqrt v) (gaussianReal 0 1) (gaussianReal 0 v) := by
    convert gaussianReal_div_const (show HasLaw id (gaussianReal 0 v) (gaussianReal 0 v) from HasLaw.id) (Real.sqrt v) using 1 <;> simp only [he,zero_div,id_eq]
  have hh := hl.measureReal_eq (p := fun z : ℝ ↦ z ≤ x/Real.sqrt v) measurableSet_Iic
  have hset : {z : ℝ | z/Real.sqrt v ≤ x/Real.sqrt v}=Iic x := by
    ext z
    exact div_le_div_iff_of_pos_right hs
  rw [hset] at hh
  rw [cdf_eq_real,cdf_eq_real]
  exact hh

/-- The variance-ratio cutoff equals the manuscript's inflation form. -/
theorem variance_ratio_cutoff (t c q : ℝ) (ht : 0 < t) (hc : 0 ≤ c) :
    q/Real.sqrt (t/(t+c))=q*Real.sqrt (1+c/t) := by
  have htc : 0 < t+c := by positivity
  have he : 1+c/t=(t+c)/t := by field_simp
  rw [he,Real.sqrt_div ht.le,Real.sqrt_div htc.le]
  have hs := (Real.sqrt_pos.mpr ht).ne'
  have hsc := (Real.sqrt_pos.mpr htc).ne'
  field_simp
end GaussianAbsoluteTail
end ResidualProcesses
