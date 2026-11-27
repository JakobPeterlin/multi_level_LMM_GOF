import ResidualProcesses.JointScalePrimary
import ResidualProcesses.SecondaryTransfer

/-! **Corollary `cor:data-driven-minp`(a), secondary part**: the vector of secondary
processes over finitely many scales converges conditionally to the joint limit.

The written proof: "The same argument applies conditionally."  The project's conditional
argument is the abstract secondary theorem `SecondaryTransfer.conditional_secondary_limit`
(the proof of Theorem `thm:secondary`): a conditional Gaussian chaining modulus of the
leading secondary process in its fitted semimetric, the domination (S4) of that semimetric
by the (O3) semimetric, (S1), the coefficient conditions of (S4), and the conditional
finite-dimensional limit (S3).  Here that theorem is applied on the joint index
`JointIndex J I`, whose pseudometric is `2^{|J|} d(s,t)` within a scale plus `2` across
scales (`JointScaleIndex`).  The per-scale ingredients transfer:

* `joint_modulus`: the per-scale chaining bounds give the joint chaining bound for the
  joint fitted semimetric `jointRho` (`2^{|J|} ρ̂_j` within scale `j`, `2` across scales):
  pairs closer than `2^{-K} ≤ 1` lie in one scale, the per-scale bound is used at level
  `K + |J|`, and the union bound over the `|J| ≤ 2^{|J|}` scales is absorbed;
* `joint_domination`, `jointZeta_tendsto`: the per-scale domination (S4) gives the joint one
  with `ζ̂ = 4^{|J|} ∑_j max(ζ̂_j, 0) → 0` in probability;
* uniform continuity of the limit paths and coefficients, and the coefficient condition,
  transfer from the scales (`JointScaleIndex`);
* (S3) is assumed jointly across scales (the corollary's "joint version of (S3)"); (S1)
  concerns the common re-estimated fixed effects.

`secondary_joint` is the resulting conditional bounded-Lipschitz limit of the vector of
secondary processes.  Its form for a deterministic limit (trivial `𝒰`), where the conditional
limit law is the law of the primary joint limit `𝔾 − Aᵀ T`, is
`JointScaleCorollary.secondary_joint_deterministic`.  Only the per-scale parts of (S4) are
assumed: the joint domination, coefficient convergence and path regularity are derived. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace JointScaleSecondary

open BoundedProcesses PrimaryCorrection StochasticBounds JointScaleIndex JointScaleIndex.JointIndex

section Semimetric

variable {J I : Type*} [Fintype J]

open Classical in
/-- The joint fitted semimetric: `2^{|J|} ρ_j(s,t)` within scale `j`, and `2` across
scales. -/
noncomputable def jointRho (ρ : J → I → I → ℝ) (p q : JointIndex J I) : ℝ :=
  if scale p = scale q then (2:ℝ) ^ (Fintype.card J) * ρ (scale p) (point p) (point q) else 2

theorem jointRho_same (ρ : J → I → I → ℝ) {p q : JointIndex J I} (h : scale p = scale q) :
    jointRho ρ p q = (2:ℝ) ^ (Fintype.card J) * ρ (scale p) (point p) (point q) := by
  simp [jointRho, h]

theorem jointRho_cross (ρ : J → I → I → ℝ) {p q : JointIndex J I} (h : scale p ≠ scale q) :
    jointRho ρ p q = 2 := by
  simp [jointRho, h]

/-- The joint domination remainder `4^{|J|} ∑_j max(ζ_j, 0)`. -/
noncomputable def jointZeta (ζ : J → ℝ) : ℝ :=
  ((2:ℝ) ^ (Fintype.card J)) ^ 2 * ∑ j, max (ζ j) 0

theorem jointZeta_nonneg (ζ : J → ℝ) : 0 ≤ jointZeta ζ := by
  unfold jointZeta
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ ↦ le_max_right _ _))

theorem le_jointZeta (ζ : J → ℝ) (j : J) :
    ((2:ℝ) ^ (Fintype.card J)) ^ 2 * ζ j ≤ jointZeta ζ := by
  unfold jointZeta
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ζ j ≤ max (ζ j) 0 := le_max_left _ _
    _ ≤ ∑ k, max (ζ k) 0 :=
      Finset.single_le_sum (f := fun k ↦ max (ζ k) 0) (fun k _ ↦ le_max_right _ _)
        (Finset.mem_univ j)

/-- The chaining budget at level `K + m` does not exceed the budget at level `K`. -/
theorem budget_shift (K m : ℕ) :
    (96 * ((K + m : ℕ) : ℝ) + 160) / (2:ℝ) ^ (K + m) ≤ (96 * (K : ℝ) + 160) / (2:ℝ) ^ K := by
  have h2m : (m : ℝ) + 1 ≤ (2:ℝ) ^ m := by
    have h := (Nat.lt_two_pow_self (n := m))
    have h' : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    exact h'
  have hK : (0:ℝ) < (2:ℝ) ^ K := by positivity
  have hm : (0:ℝ) < (2:ℝ) ^ m := by positivity
  rw [pow_add, div_le_div_iff₀ (mul_pos hK hm) hK]
  push_cast
  have hKnn : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have hmnn : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (96 * (K:ℝ) + 160) * ((m:ℝ) + 1) ≤ (96 * (K:ℝ) + 160) * (2:ℝ) ^ m :=
    mul_le_mul_of_nonneg_left h2m (by positivity)
  have h2 : 96 * ((K:ℝ) + m) + 160 ≤ (96 * (K:ℝ) + 160) * ((m:ℝ) + 1) := by nlinarith
  calc (96 * ((K:ℝ) + m) + 160) * (2:ℝ) ^ K ≤ ((96 * (K:ℝ) + 160) * (2:ℝ) ^ m) * (2:ℝ) ^ K :=
        mul_le_mul_of_nonneg_right (h2.trans h1) hK.le
    _ = (96 * (K:ℝ) + 160) * ((2:ℝ) ^ K * (2:ℝ) ^ m) := by ring

/-- The union over `m ≤ 2^m` scales of the level-`(K + m)` tails is at most the
level-`K` tail. -/
theorem tail_shift (K m : ℕ) : (m : ℝ) * (60 / (2:ℝ) ^ (K + m)) ≤ 60 / (2:ℝ) ^ K := by
  have h2m : (m : ℝ) ≤ (2:ℝ) ^ m := by
    have h := (Nat.lt_two_pow_self (n := m))
    have h' : (m : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    exact h'.le
  have hK : (0:ℝ) < (2:ℝ) ^ K := by positivity
  have hm : (0:ℝ) < (2:ℝ) ^ m := by positivity
  rw [pow_add, mul_div_assoc', div_le_div_iff₀ (mul_pos hK hm) hK]
  nlinarith

/-- **The joint chaining modulus.**  Per-scale conditional modulus bounds of the leading
secondary processes in their fitted semimetrics give the same bound for the joint leading
process in the joint fitted semimetric. -/
theorem joint_modulus {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    (W : J → Ξ → BoundedPath I) (ρ : J → I → I → ℝ)
    (h : ∀ j (K : ℕ), ν {ξ | ∃ s t, ρ j s t < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K < |W j ξ s - W j ξ t|} ≤ ENNReal.ofReal (60/(2:ℝ)^K))
    (K : ℕ) :
    ν {ξ | ∃ p q, jointRho ρ p q < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K < |join (fun j ↦ W j ξ) p - join (fun j ↦ W j ξ) q|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  set m : ℕ := Fintype.card J with hm
  have hK1 : 1/(2:ℝ)^K ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  calc ν {ξ | ∃ p q, jointRho ρ p q < 1/(2:ℝ)^K ∧
        (96*(K:ℝ)+160)/(2:ℝ)^K < |join (fun j ↦ W j ξ) p - join (fun j ↦ W j ξ) q|}
      ≤ ν (⋃ j, {ξ | ∃ s t, ρ j s t < 1/(2:ℝ)^(K+m) ∧
          (96*((K+m : ℕ):ℝ)+160)/(2:ℝ)^(K+m) < |W j ξ s - W j ξ t|}) := by
        apply measure_mono
        rintro ξ ⟨p, q, hρ, hgt⟩
        have hpq : scale p = scale q := by
          by_contra hne
          rw [jointRho_cross ρ hne] at hρ
          linarith
        rw [jointRho_same ρ hpq] at hρ
        refine Set.mem_iUnion.mpr ⟨scale p, point p, point q, ?_, ?_⟩
        · rw [pow_add, one_div, mul_inv, ← one_div, ← div_eq_mul_inv,
            lt_div_iff₀ (by positivity), mul_comm]
          exact hρ
        · have hb := budget_shift K m
          have hq : join (fun j ↦ W j ξ) q = W (scale p) ξ (point q) := by
            rw [join_apply, hpq]
          rw [join_apply, hq] at hgt
          linarith
    _ ≤ ∑ j, ν {ξ | ∃ s t, ρ j s t < 1/(2:ℝ)^(K+m) ∧
          (96*((K+m : ℕ):ℝ)+160)/(2:ℝ)^(K+m) < |W j ξ s - W j ξ t|} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : J, ENNReal.ofReal (60/(2:ℝ)^(K+m)) := Finset.sum_le_sum (fun j _ ↦ h j (K+m))
    _ = ENNReal.ofReal (m * (60/(2:ℝ)^(K+m))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (60/(2:ℝ)^K) := ENNReal.ofReal_le_ofReal (tail_shift K m)

variable [PseudoMetricSpace I]

/-- **The joint domination (S4).**  Per-scale domination of the fitted semimetrics by the
(O3) semimetric gives domination of the joint fitted semimetric by the joint index
pseudometric. -/
theorem joint_domination (ρ : J → I → I → ℝ) (ζ : J → ℝ)
    (h : ∀ j s t, (ρ j s t)^2 ≤ (dist s t)^2 + ζ j) (p q : JointIndex J I) :
    (jointRho ρ p q)^2 ≤ (dist p q)^2 + jointZeta ζ := by
  set c : ℝ := (2:ℝ) ^ (Fintype.card J) with hc
  by_cases hpq : scale p = scale q
  · rw [jointRho_same ρ hpq, dist_eq, crossTerm_of_eq hpq, add_zero]
    have h1 := h (scale p) (point p) (point q)
    have h2 := le_jointZeta ζ (scale p)
    rw [← hc] at h2 ⊢
    have hc2 : 0 ≤ c ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left h1 hc2
    nlinarith
  · rw [jointRho_cross ρ hpq, dist_eq, crossTerm_of_ne hpq]
    have h0 : 0 ≤ c * dist (point p) (point q) := by positivity
    have hz := jointZeta_nonneg ζ
    nlinarith

/-- The joint domination remainder vanishes in probability. -/
theorem jointZeta_tendsto {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ζ : J → ℕ → Ω → ℝ)
    (h : ∀ j (r : ℝ), 0 < r → Tendsto (fun n ↦ P {ω | r < ζ j n ω}) atTop (𝓝 0)) :
    ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ P {ω | r < jointZeta (fun j ↦ ζ j n ω)}) atTop (𝓝 0) := by
  intro r hr
  set m : ℕ := Fintype.card J with hm
  set c : ℝ := ((2:ℝ) ^ m) ^ 2 with hc
  have hcpos : 0 < c := by positivity
  set r' : ℝ := r / (c * (m + 1)) with hr'
  have hr'pos : 0 < r' := by positivity
  have hsum : Tendsto (fun n ↦ ∑ j, P {ω | r' < ζ j n ω}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun j _ ↦ h j r' hr'pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    (fun n ↦ ?_)
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω
  by_contra hcon
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hcon
  have hle : ∑ j, max (ζ j n ω) 0 ≤ ∑ _j : J, r' :=
    Finset.sum_le_sum (fun j _ ↦ max_le (hcon j) hr'pos.le)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hm] at hle
  have hz : jointZeta (fun j ↦ ζ j n ω) ≤ c * (m * r') := by
    unfold jointZeta
    rw [← hm, ← hc]
    exact mul_le_mul_of_nonneg_left hle hcpos.le
  have hcalc : c * (m * r') ≤ r := by
    rw [hr']
    have hm1 : (0:ℝ) < m + 1 := by positivity
    rw [show c * (m * (r / (c * (m + 1)))) = r * (m / (m + 1)) by field_simp]
    have : (m:ℝ) / (m + 1) ≤ 1 := by rw [div_le_one hm1]; linarith
    nlinarith
  linarith

end Semimetric

section Main

variable {Ω E Ω' I J p : Type*} {Ξ : ℕ → Type*} [MeasurableSpace Ω] [∀ n, MeasurableSpace (Ξ n)]
  [MeasurableSpace E] [MeasurableSpace Ω'] [PseudoMetricSpace I] [Nonempty I]
  [Fintype J] [Nonempty J] [Fintype p]
  [MeasurableSpace (BoundedPath (JointIndex J I))] [BorelSpace (BoundedPath (JointIndex J I))]
  [MeasurableSpace (p → BoundedPath (JointIndex J I))]
  [BorelSpace (p → BoundedPath (JointIndex J I))]

/-- **Corollary `cor:data-driven-minp`(a), secondary processes, abstract form.**  For every
scale `j`, let the leading secondary process `W#_j` satisfy the conditional chaining modulus
in its fitted semimetric `ρ̂_j` off a common bad event, and let (S4) hold per scale
(domination of `ρ̂_j` by the (O3) semimetric up to `ζ̂_j → 0`, convergence of the fitted
coefficients `Â_j` and uniform continuity of the limiting coefficients and of the limiting
process paths).  Let (S1) hold for the common re-estimated fixed effects, and assume the
joint version of (S3) across scales: for finite sets of (scale, threshold) pairs the
conditional law of `((W#_j(t))_{(j,t)}, T#)` converges in bounded-Lipschitz distance, in
outer probability, to the conditional law of `((𝔾(j,t))_{(j,t)}, T)` given `𝒰`.

Then the vector of secondary processes `Ŵ#_j = W#_j − Â_jᵀ √n(β̂# − β̂)`, as one joint path,
converges conditionally, in the bounded-Lipschitz sense and in outer probability, to the
joint limit `𝔾 − Aᵀ T` given `𝒰`. -/
theorem secondary_joint (htot : TotallyBounded (Set.univ : Set I))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (env : Ω → E) (henv : Measurable env) (κ : Kernel E Ω') [IsMarkovKernel κ]
    (G : Ω' → BoundedPath (JointIndex J I)) (Tl : Ω' → p → ℝ)
    (Alim : E → p → BoundedPath (JointIndex J I))
    (hG : Measurable G) (hTl : Measurable Tl) (hAlim : Measurable Alim)
    (Wlead : J → (n : ℕ) → Ω → Ξ n → BoundedPath I) (Ssharp Tsharp : (n : ℕ) → Ω → Ξ n → p → ℝ)
    (Ahat : J → ℕ → Ω → p → BoundedPath I)
    (hW : ∀ n ω, Measurable (fun ξ ↦ join (fun j ↦ Wlead j n ω ξ)))
    (hS : ∀ n ω, Measurable (Ssharp n ω)) (hT : ∀ n ω, Measurable (Tsharp n ω))
    (ρhat : J → ℕ → Ω → I → I → ℝ) (ζhat : J → ℕ → Ω → ℝ) (Bad : ℕ → Set Ω)
    (hBad : Tendsto (fun n ↦ P (Bad n)) atTop (𝓝 0))
    (hmod : ∀ j n ω, ω ∉ Bad n → ∀ K : ℕ, ν n {ξ | ∃ s t, ρhat j n ω s t < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K < |Wlead j n ω ξ s - Wlead j n ω ξ t|} ≤
        ENNReal.ofReal (60/(2:ℝ)^K))
    (hdom : ∀ j n, ∀ᵐ ω ∂P, ω ∉ Bad n → ∀ s t,
      (ρhat j n ω s t)^2 ≤ (dist s t)^2 + ζhat j n ω)
    (hζ : ∀ j (r : ℝ), 0 < r → Tendsto (fun n ↦ P {ω | r < ζhat j n ω}) atTop (𝓝 0))
    (hA : ∀ j, Small (fun _ ↦ P) (fun n ω i ↦ Ahat j n ω i - slice j (Alim (env ω) i)))
    (hAcont : ∀ j, ∀ᵐ e ∂(P.map env), ∀ i, UniformContinuous (fun s ↦ slice j (Alim e i) s))
    (hGcont : ∀ j, ∀ᵐ x ∂((P.map env) ⊗ₘ κ), UniformContinuous (fun s ↦ slice j (G x.2) s))
    (hS1tight : ∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun n ↦ P {ω |
      ENNReal.ofReal η < ν n {ξ | M < ‖Tsharp n ω ξ‖}}) atTop (𝓝 0))
    (hS1lin : ∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun n ↦ P {ω |
      ENNReal.ofReal η < ν n {ξ | ε < ‖Ssharp n ω ξ - Tsharp n ω ξ‖}}) atTop (𝓝 0))
    (hS3 : ∀ (S : Finset (JointIndex J I)) (ε : ℝ), 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ f : BoundedContinuousFunction ((S → ℝ) × (p → ℝ)) ℝ,
        LipschitzWith 1 f ∧ (∀ z, |f z| ≤ 1) ∧
        ε < |(∫ ξ, f ((fun s : S ↦ Wlead (scale s.val) n ω ξ (point s.val)),
            Tsharp n ω ξ) ∂ν n) -
          (∫ x, f ((fun s : S ↦ G x s.val), Tl x) ∂κ (env ω))|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (join (fun j ↦ Wlead j n ω ξ - correction (Ahat j n ω) (Ssharp n ω ξ)))
            ∂ν n) -
          (∫ x, h (G x - correction (Alim (env ω)) (Tl x)) ∂κ (env ω))|}) atTop (𝓝 0) := by
  intro ε hε
  have hmain := SecondaryTransfer.conditional_secondary_limit (I := JointIndex J I)
    (totallyBounded_univ htot) P ν env henv κ G Tl Alim hG hTl hAlim
    (fun n ω ξ ↦ join (fun j ↦ Wlead j n ω ξ)) Ssharp Tsharp
    (fun n ω i ↦ join (fun j ↦ Ahat j n ω i)) hW hS hT
    (fun n ω ↦ jointRho (fun j ↦ ρhat j n ω)) (fun n ω ↦ jointZeta (fun j ↦ ζhat j n ω))
    Bad hBad
    (fun n ω hω K ↦ joint_modulus (ν n) (fun j ξ ↦ Wlead j n ω ξ) (fun j ↦ ρhat j n ω)
      (fun j K ↦ hmod j n ω hω K) K)
    (fun n ↦ by
      filter_upwards [ae_all_iff.mpr (fun j ↦ hdom j n)] with ω hω hbad p q
      exact joint_domination _ _ (fun j s t ↦ hω j hbad s t) p q)
    (jointZeta_tendsto P ζhat hζ)
    (small_vec_of_slices _ _ (fun j ↦ by
      simpa only [Pi.sub_apply, slice_sub, slice_join] using hA j))
    (by
      filter_upwards [ae_all_iff.mpr hAcont] with e he i
      exact uniformContinuous_of_slices _ (fun j ↦ he j i))
    (by
      filter_upwards [ae_all_iff.mpr hGcont] with x hx
      exact uniformContinuous_of_slices _ hx)
    hS1tight hS1lin hS3 ε hε
  have heq (n : ℕ) (ω : Ω) (ξ : Ξ n) :
      join (fun j ↦ Wlead j n ω ξ - correction (Ahat j n ω) (Ssharp n ω ξ)) =
        join (fun j ↦ Wlead j n ω ξ) -
          correction (fun i ↦ join (fun j ↦ Ahat j n ω i)) (Ssharp n ω ξ) := by
    rw [join_sub', join_correction]
  simp only [heq]
  exact hmain

end Main

end JointScaleSecondary
end ResidualProcesses
