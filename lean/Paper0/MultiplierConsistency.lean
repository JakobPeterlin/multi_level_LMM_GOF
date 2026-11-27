import Paper0.FittedDrawMoments
import Paper0.OraclePath
import ResidualProcesses.Consistency
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The KS part of Theorem 10. The reference law is conditional on the
fit throughout. The rank experiment uses independent draws given the data. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped ENNReal
namespace P0.MultiplierConsistency
open ResidualProcesses BoundedProcesses FittedDrawMoments

variable {J L T Ω : Type*} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  {I : J → Type*} [∀ j, Fintype (I j)] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ}

noncomputable def secondary (G : Matrix (Fin n) L ℝ) (unit : (Σ j,I j) ≃ Fin n)
    (g : Fin n → ℝ) (draw : Ω → J → ℝ) (w : T → ℕ → ℝ) (hw : ∀ t i, 0 ≤ w t i ∧ w t i ≤ 1) (ω : Ω) :
    BoundedPath T :=
  OraclePath.curve ((Real.sqrt n)⁻¹ • projected G unit g draw ω)
    (fun t (i : Fin n) ↦ w t i.val) (fun t i ↦ by simpa [abs_of_nonneg (hw t i).1] using (hw t i).2)

theorem at_threshold (G : Matrix (Fin n) L ℝ) (unit : (Σ j,I j) ≃ Fin n)
    (g : Fin n → ℝ) (draw : Ω → J → ℝ) (w : T → ℕ → ℝ) (hw : ∀ t i, 0 ≤ w t i ∧ w t i ≤ 1)
    (ω : Ω) (t : T) :
    secondary G unit g draw w hw ω t =
      (Real.sqrt n)⁻¹*(∑ i ∈ range n, w t i*padded (projected G unit g draw ω) i) := by
  change (∑ i : Fin n, w t i.val*((Real.sqrt n)⁻¹*(projected G unit g draw ω i)))=_
  have e : (∑ i ∈ range n, w t i*padded (projected G unit g draw ω) i) =
      ∑ i : Fin n, w t i.val*projected G unit g draw ω i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ w t i*padded (projected G unit g draw ω) i)]
    simp [padded]
  rw [e,mul_sum]; apply sum_congr rfl; intro i _; ring

theorem ks_tail (G : Matrix (Fin n) L ℝ) (unit : (Σ j,I j) ≃ Fin n)
    (g : Fin n → ℝ) (draw : Ω → J → ℝ) (w : T → ℕ → ℝ)
    (hw : ∀ t i, 0 ≤ w t i ∧ w t i ≤ 1) (mono : ∀ t, Antitone (w t))
    (lp : ∀ j, MemLp (fun ω ↦ draw ω j) 2 P)
    (iso : ∀ i j, (∫ ω, draw ω i*draw ω j ∂P)=if i=j then 1 else 0)
    {D : ℝ} (hD : 0≤D) (bound : ∀ j, ∑ i, (g (unit ⟨j,i⟩))^2 ≤ D)
    (hn : 0<n) {c : ℝ} (hc : 0<c) :
    P.real {ω | c*Real.sqrt n ≤ ‖secondary G unit g draw w hw ω‖} ≤
      ((Nat.clog 2 n:ℝ)+1)^2*D/((c/2)^2*n) := by
  apply (measureReal_mono ?_).trans (crossing G unit g draw lp iso hD bound _ hn (Nat.le_pow_clog (by decide : 1<2) n) w hw mono (half_pos hc))
  intro ω h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have a := Real.sqrt_pos.mpr hn'
  obtain ⟨t,ht⟩ := Consistency.exists_coord_of_norm_gt (secondary G unit g draw w hw ω)
    (show 0≤(c/2)*Real.sqrt n by positivity) (lt_of_lt_of_le (by nlinarith [mul_pos hc a]) h)
  refine ⟨t,?_⟩; rw [at_threshold,abs_mul,abs_of_pos (inv_pos.mpr a),← div_eq_inv_mul] at ht
  have aux := (lt_div_iff₀ a).mp ht
  rw [mul_assoc,← sq,Real.sq_sqrt hn'.le] at aux
  exact aux.le

theorem log_bound {n : ℕ} (hn : 1≤n) : (Nat.clog 2 n : ℝ)+1 ≤
    (2/Real.log 2)*Real.log (2*n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_nonneg hn'
  have h := Nat.ceil_lt_add_one (show 0≤Real.logb 2 n from div_nonneg hlog h2.le)
  have ceilEq : ⌈Real.logb 2 n⌉₊ = Nat.clog 2 n := by simpa using Real.natCeil_logb_natCast 2 n
  rw [ceilEq] at h
  rw [Real.logb] at h
  rw [Real.log_mul (by norm_num) (by positivity)]
  field_simp [h2.ne'] at h ⊢
  linarith

/-- The rate in Theorem 10 with its natural logarithm and the observed
unit contributions. This bound holds at the fitted ordering on each data set. -/
theorem ks_log_tail (G : Matrix (Fin n) L ℝ) (unit : (Σ j,I j) ≃ Fin n)
    (g : Fin n → ℝ) (draw : Ω → J → ℝ) (w : T → ℕ → ℝ)
    (hw : ∀ t i, 0 ≤ w t i ∧ w t i ≤ 1) (mono : ∀ t, Antitone (w t))
    (lp : ∀ j, MemLp (fun ω ↦ draw ω j) 2 P)
    (iso : ∀ i j, (∫ ω, draw ω i*draw ω j ∂P)=if i=j then 1 else 0)
    {D : ℝ} (hD : 0≤D) (bound : ∀ j, ∑ i, (g (unit ⟨j,i⟩))^2 ≤ D)
    (hn : 0<n) {c : ℝ} (hc : 0<c) :
    P.real {ω | c*Real.sqrt n ≤ ‖secondary G unit g draw w hw ω‖} ≤
      ((2/Real.log 2)^2/(c/2)^2) * (D*Real.log (2*n)^2/n) := by
  apply (ks_tail G unit g draw w hw mono lp iso hD bound hn hc).trans
  have e := pow_le_pow_left₀ (by positivity : 0≤(Nat.clog 2 n:ℝ)+1) (log_bound hn) 2
  calc _ ≤ ((2/Real.log 2)*Real.log (2*n))^2*D/((c/2)^2*n) := by gcongr
       _ = _ := by ring

/-- Root CvM with empirical or arbitrary probability masses on the fitted
grid. Its conditional upper tail costs the largest unit energy divided by n. -/
theorem cvm_tail {K : Type*} [Fintype K] (G : Matrix (Fin n) L ℝ) (unit : (Σ j,I j) ≃ Fin n)
    (g : Fin n → ℝ) (draw : Ω → J → ℝ) (w : K → Fin n → ℝ)
    (hw : ∀ t i, 0 ≤ w t i ∧ w t i ≤ 1) (mass : K → ℝ) (hm : ∀ t, 0 ≤ mass t) (total : ∑ t, mass t=1)
    (lp : ∀ j, MemLp (fun ω ↦ draw ω j) 2 P)
    (iso : ∀ i j, (∫ ω, draw ω i*draw ω j ∂P)=if i=j then 1 else 0)
    {D : ℝ} (hD : 0≤D) (bound : ∀ j, ∑ i, (g (unit ⟨j,i⟩))^2 ≤ D)
    (hn : 0<n) {c : ℝ} (hc : 0<c) :
    let stat := fun ω ↦ Real.sqrt ((∑ t, mass t*(w t ⬝ᵥ projected G unit g draw ω)^2)/n)
    P.real {ω | c*Real.sqrt n ≤ stat ω} ≤ D/(c^2*n) := by
  let E := fun ω ↦ ∑ t, mass t*(w t ⬝ᵥ projected G unit g draw ω)^2
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pos ω : 0≤E ω := sum_nonneg (fun t _ ↦ mul_nonneg (hm t) (sq_nonneg _))
  have hi (t : K) := contrast_moment G unit g draw lp iso hD bound (w t)
  have m : (∫ ω, E ω ∂P) ≤ D*n := by
    apply ReferenceMoments.grid_energy (fun t ω ↦ w t ⬝ᵥ projected G unit g draw ω) mass hm total (fun t ↦ (hi t).1)
    intro t; apply (hi t).2.trans; apply mul_le_mul_of_nonneg_left _ hD
    have h₁ (i : Fin n) : (w t i)^2 ≤ 1 := by nlinarith [(hw t i).1,(hw t i).2,mul_nonneg (hw t i).1 (sub_nonneg.mpr (hw t i).2)]
    simpa using sum_le_sum (s:=univ) (fun i _ ↦ h₁ i)
  have mark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ pos)
    (integrable_finsetSum _ (fun t _ ↦ (hi t).1.const_mul (mass t))) ((c*n)^2)
  change (c*n)^2*P.real {ω | (c*n)^2 ≤ E ω} ≤ ∫ ω, E ω ∂P at mark
  apply (measureReal_mono (μ:=P) (s₂:={ω | (c*n)^2 ≤ E ω}) ?_).trans
  · rw [le_div_iff₀ (by positivity)]; apply le_of_mul_le_mul_right (a:=(n:ℝ)) _ nn
    nlinarith only [mark.trans m]
  · intro ω h
    change c*Real.sqrt n ≤ Real.sqrt (E ω/n) at h
    have e := (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr h
    rw [mul_pow,Real.sq_sqrt nn.le,Real.sq_sqrt (div_nonneg (pos ω) nn.le)] at e
    change (c*n)^2 ≤ E ω
    simpa only [mul_pow,mul_assoc,← sq] using (le_div_iff₀ nn).mp e

/-- With one fresh draw per observation the maximal energy is one.
The logarithmic KS factor therefore always disappears on the signal scale. -/
theorem fresh_rate : Tendsto (fun n : ℕ ↦ Real.log (2*n)^2/(n:ℝ)) atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ ↦ 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have a := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero.comp t
  have b : Tendsto (fun n : ℕ ↦ Real.log (2*(n:ℝ))^2/(2*n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_one,Real.rpow_two] using a
  simpa only [mul_zero] using (b.const_mul 2).congr (fun n ↦ by ring)

/-- Multiplication by a fixed constant preserves the o-in-probability
condition, also for an outer probability on the fitted data. -/
theorem scale_rate {S : Type*} [MeasurableSpace S] (P : Measure S) (r : ℕ → S → ℝ)
    (h : ∀ ε>0, Tendsto (fun n ↦ P {z | ε < r n z}) atTop (𝓝 0))
    {C : ℝ} (hc : 0<C) : ∀ ε>0, Tendsto (fun n ↦ P {z | ε < C*r n z}) atTop (𝓝 0) := by
  intro ε he
  simpa only [div_lt_iff₀ hc,mul_comm C] using h (ε/C) (div_pos he hc)

/-- The small upper-tail probability gives the fixed-B Monte Carlo conclusion.
The observed path can have arbitrary law. The event that it falls below the
signal and the conditional bound on a secondary draw are both data-dependent. -/
theorem rejection {S : Type*} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)] (Q : ∀ n, Measure (A n)) [∀ n, IsProbabilityMeasure (Q n)]
    (obs : ℕ → S → BoundedPath T) (sec : (n : ℕ) → S → A n → BoundedPath T)
    (signal : ℕ → ℝ) (rate : ℕ → S → ℝ)
    (hs : Tendsto (fun n ↦ P {z | ‖obs n z‖ < signal n}) atTop (𝓝 0))
    (hr : ∀ ε>0, Tendsto (fun n ↦ P {z | ε < rate n z}) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ z, (Q n).real {ω | signal n ≤ ‖sec n z ω‖} ≤ rate n z)
    (B : ℕ) (α : ℝ) (hα : 1 ≤ α*((B:ℝ)+1)) :
    (∀ ε>0, Tendsto (fun n ↦ P {z | ENNReal.ofReal ε < Q n {ω | ‖obs n z‖ ≤ ‖sec n z ω‖}}) atTop (𝓝 0)) ∧
    ∀ ε>0, Tendsto (fun n ↦ P {z | ENNReal.ofReal ε <
      Measure.pi (fun _ : Fin B ↦ Q n) {v | α < Consistency.mcPValue B ‖obs n z‖ (fun ω ↦ ‖sec n z ω‖) v}}) atTop (𝓝 0) := by
  have hp (ε : ℝ) (he : 0<ε) : Tendsto (fun n ↦ P {z | ENNReal.ofReal ε < Q n {ω | ‖obs n z‖ ≤ ‖sec n z ω‖}}) atTop (𝓝 0) := by
    have sum := hs.add (hr ε he); rw [add_zero] at sum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds sum (Eventually.of_forall fun _ ↦ zero_le)
    filter_upwards [h] with n hn
    apply (measure_mono ?_).trans (measure_union_le _ _)
    intro z hz
    by_cases low : ‖obs n z‖ < signal n
    · exact Or.inl low
    · apply Or.inr
      apply lt_of_lt_of_le _ (hn z)
      apply lt_of_lt_of_le _ (measureReal_mono (fun ω hh ↦ (not_lt.mp low).trans hh))
      exact (ENNReal.ofReal_lt_iff_lt_toReal he.le (measure_ne_top _ _)).mp hz
  exact ⟨hp,Consistency.mc_pvalue_rejects P Q obs sec hp B α hα⟩

end P0.MultiplierConsistency
