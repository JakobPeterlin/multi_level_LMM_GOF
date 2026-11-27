import Paper0.SmoothReplacement

/-! Uniform stochastic equicontinuity of the oracle quintic path. Its random
Lipschitz constant has a dimension-independent first-moment bound. -/
open Finset MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
namespace P0.SmoothOracleModulus
open ResidualProcesses QuinticSmoothing ScoreEnvelope ProjectedScore
variable {n : ℕ} {K Ω : Type*} [Fintype K] [DecidableEq K] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

noncomputable def path (r v : Fin n → ℝ) (l t : ℝ) := score r (fun i ↦ base (v i+l*t))

theorem modulus (G : Matrix (Fin n) K ℝ) (e : Ω → Fin n → ℝ)
    (h2 : ∀ i, MemLp (fun ω ↦ e ω i) 2 P)
    (iso : ∀ i j, (∫ ω, e ω i*e ω j ∂P) = if i=j then 1 else 0)
    (v : Fin n → ℝ) (l δ ε : ℝ) (hd : 0 ≤ δ) (he : 0 < ε) :
    P {ω | ∃ s ∈ Set.Icc (0:ℝ) 1, ∃ t ∈ Set.Icc (0:ℝ) 1, |s-t| ≤ δ ∧
          ε < |path (marks G (e ω)) v l s - path (marks G (e ω)) v l t|} ≤
      ENNReal.ofReal (δ*(30*|l|+2*(360*|l| * |l|))/ε) := by
  let w := fun t i ↦ baseFirst (v i+l*t)*l
  have near (s t : ℝ) (i : Fin n) : |(v i+l*s)-(v i+l*t)| ≤ |l| * |s-t| := by
    rw [show v i+l*s-(v i+l*t)=l*(s-t) by ring,abs_mul]
  have spec := SmoothReplacement.derivative_curve (fun t i ↦ v i+l*t) baseFirst (fun _ ↦ l)
    (by norm_num : (0:ℝ) ≤ 360) (abs_nonneg l) MeanFunction.abs_baseFirst_le
    QuinticBump.abs_baseFirst_sub_le near (fun _ ↦ le_rfl)
  let L := 360*|l| * |l|
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let H := fun ω ↦ envelope (marks G (e ω)) w L
  have hh := SmoothReplacement.curve G e h2 iso w (by positivity : 0 ≤ 30*|l|) hL spec.1 spec.2
  have hN ω : 0 ≤ H ω := by unfold H envelope; positivity
  have deriv (r : Fin n → ℝ) t : HasDerivAt (path r v l) (score r (w t)) t := by
    change HasDerivAt (fun s ↦ ∑ i, base (v i+l*s)*r i) (∑ i, (baseFirst (v i+l*t)*l)*r i) t
    apply HasDerivAt.fun_sum; intro i _
    have hi : HasDerivAt (fun z : ℝ ↦ v i+l*z) l t := by
      simpa using ((hasDerivAt_id t).const_mul l).const_add (v i)
    exact ((base_hasDerivAt _).comp t hi).mul_const (r i)
  have lip ω {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      |path (marks G (e ω)) v l s-path (marks G (e ω)) v l t| ≤ H ω*|s-t| := by
    apply (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (deriv (marks G (e ω)) x).hasDerivWithinAt) _ ht hs
    exact fun x hx ↦ score_le_envelope _ w hL hx spec.2
  apply (measure_mono (t:={ω | ε < δ*H ω}) ?_).trans
  · apply (SlopeActivity.markov_nonnegative P _ (hh.1.const_mul δ)
      (fun ω ↦ mul_nonneg hd (hN ω)) ε he).trans
    rw [integral_const_mul]; exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh.2 hd) he.le)
  · rintro ω ⟨s,hs,t,ht,hdist,big⟩
    exact big.trans_le ((lip ω hs ht).trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hdist (hN ω)))
end P0.SmoothOracleModulus
