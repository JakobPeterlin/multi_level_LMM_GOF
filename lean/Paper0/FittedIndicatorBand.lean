import Paper0.IndicatorRate

/-! Primary and conditional replacement for fitted multivariable indicator
orderings. The fitted linear predictor and the observed marks may use
the same errors. Ties use the weak inequality of the manuscript. -/
open MeasureTheory ProbabilityTheory Finset Matrix Filter Topology Set
open scoped ENNReal NNReal
namespace P0.FittedIndicatorBand
open ScoreEnvelope ProjectedScore IndicatorBand
variable {E Ω Δ : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace Ω] [MeasurableSpace Δ]
variable {K : ℕ → Type*} [∀ n,Fintype (K n)] [∀ n,DecidableEq (K n)]

noncomputable def weight (y t : ℝ) : ℝ := if y≤t then 1 else 0

omit [FiniteDimensional ℝ E] in
private theorem cut {n : ℕ} (z : Fin n → E) (f : E →ₗ[ℝ] ℝ) (t : ℝ) :
    univ.filter (fun i ↦ f (z i)≤t) ∈ HalfspacePatterns.cuts (fun i ↦ (z i,(1:ℝ))) := by
  classical
  unfold HalfspacePatterns.cuts
  apply mem_filter.mpr
  let l := (f.comp (LinearMap.fst ℝ E ℝ))-t • (LinearMap.snd ℝ E ℝ)
  exact ⟨Finset.mem_univ _,l,fun i ↦ by simp [l]⟩

omit [FiniteDimensional ℝ E] in
private theorem witness {n : ℕ} (z : Fin n → E) (a f : E →ₗ[ℝ] ℝ) (t h : ℝ) (b : ℝ≥0)
    (close : ∀ i, |f (z i)-a (z i)|≤h)
    (size : ((univ.filter (fun i ↦ |a (z i)-t|≤h)).card:ℝ)≤n*b) :
    ∃ p ∈ patterns (fun i ↦ (z i,(1:ℝ))) b, ∀ i,
      diff p i=weight (f (z i)) t-weight (a (z i)) t := by
  let p := (univ.filter (fun i ↦ f (z i)≤t),univ.filter (fun i ↦ a (z i)≤t))
  refine ⟨p,in_patterns _ (cut z f t) (cut z a t) _ size ?_,?_⟩
  · intro i hi
    simp only [mem_filter,Finset.mem_univ,true_and,not_le] at hi
    have hc := abs_le.mp (close i)
    simp only [p,mem_filter,Finset.mem_univ,true_and]
    rcases lt_abs.mp hi with h1 | h1
    · constructor <;> intro hx <;> linarith
    · constructor <;> intro hx <;> linarith
  · intro i; simp [diff,p,weight]

variable (P : ℕ → Measure Ω) [∀ n,IsProbabilityMeasure (P n)] (z : (n : ℕ) → Fin n → E)
  (G : (n : ℕ) → Matrix (Fin n) (K n) ℝ) (a : ℕ → E →ₗ[ℝ] ℝ) (f : ℕ → Ω → E →ₗ[ℝ] ℝ)
  (T : Set ℝ) (h : ℕ → ℝ) (b : ℕ → ℝ≥0)
  (size : ∀ n t, t∈T → ((univ.filter (fun i ↦ |a n (z n i)-t|≤h n)).card:ℝ)≤n*b n)
  (bad : Tendsto (fun n ↦ P n {x | ∃ i, h n < |f n x (z n i)-a n (z n i)|}) atTop (𝓝 0))
  (thin : Tendsto (fun n ↦ (b n:ℝ)*Real.log ((n:ℝ)+1)) atTop (𝓝 0))

noncomputable def error {n : ℕ} (v : Fin n → ℝ) (x : Ω) (t : ℝ) :=
  score (marks (G n) v) (fun i ↦ weight (f n x (z n i)) t) -
  score (marks (G n) v) (fun i ↦ weight (a n (z n i)) t)

omit [MeasurableSpace Ω] [FiniteDimensional ℝ E] in
include size in
private theorem event {n : ℕ} (x : Ω) (v : Fin n → ℝ) (ε : ℝ)
    (close : ∀ i, |f n x (z n i)-a n (z n i)|≤h n)
    (ex : ∃ t∈T, ε< |error z G a f v x t|) :
    ∃ p ∈ patterns (fun i ↦ (z n i,(1:ℝ))) (b n), ε≤ |score (marks (G n) v) (diff p)| := by
  obtain ⟨t,ht,he⟩ := ex
  obtain ⟨p,hp,id⟩ := witness (z n) (a n) (f n x) t (h n) (b n) close (size n t ht)
  refine ⟨p,hp,?_⟩
  simpa only [error,score,id,sub_mul,mul_sub,sum_sub_distrib] using he.le

include size bad thin in
theorem primary (e : (n : ℕ) → Ω → Fin n → ℝ) (ind : ∀ n, iIndepFun (fun i x ↦ e n x i) (P n))
    (C : ℝ≥0) (hp : 0<C) (mgf : ∀ n i, HasSubgaussianMGF (fun x ↦ e n x i) C (P n)) {ε : ℝ} (he : 0<ε) :
    Tendsto (fun n ↦ P n {x | ∃ t∈T, ε< |error z G a f (e n x) x t|}) atTop (𝓝 0) := by
  have lim := IndicatorRate.replacement P (fun n i ↦ (z n i,(1:ℝ))) G e ind hp mgf b thin he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using bad.add lim) (fun _ ↦ zero_le)
  intro n; apply (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx; by_cases hh : ∃ i, h n< |f n x (z n i)-a n (z n i)|
  · exact Or.inl hh
  · obtain ⟨⟨j,k⟩,hp,hv⟩ := event z G a f T h b size x _ ε (fun i ↦ le_of_not_gt (fun hi ↦ hh ⟨i,hi⟩)) hx
    exact Or.inr ⟨j,k,hp,hv⟩

omit [∀ n,IsProbabilityMeasure (P n)] in
include size bad thin in
theorem secondary (Q : ℕ → Measure Δ) [∀ n,IsProbabilityMeasure (Q n)] (e : (n : ℕ) → Δ → Fin n → ℝ)
    (ind : ∀ n, iIndepFun (fun i x ↦ e n x i) (Q n)) (C : ℝ≥0) (hp : 0<C)
    (mgf : ∀ n i, HasSubgaussianMGF (fun x ↦ e n x i) C (Q n)) {ε η : ℝ} (he : 0<ε) (ha : 0<η) :
    Tendsto (fun n ↦ P n {x | ENNReal.ofReal η < Q n {u | ∃ t∈T, ε< |error z G a f (e n u) x t|}}) atTop (𝓝 0) := by
  have lim := IndicatorRate.replacement Q (fun n i ↦ (z n i,(1:ℝ))) G e ind hp mgf b thin he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bad (Eventually.of_forall (fun _ ↦ zero_le))
  filter_upwards [lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr ha))] with n hn
  apply measure_mono; intro x hx; by_contra hh
  have close i := le_of_not_gt (fun hi ↦ hh ⟨i,hi⟩)
  exact (lt_of_le_of_lt (measure_mono (fun u hu ↦ event z G a f T h b size x (e n u) ε close hu)) hn).not_gt hx
end P0.FittedIndicatorBand
