import ResidualProcesses.LMMGlobalOracle
import ResidualProcesses.OrderingDomination

/-! Two remarks of the paper about the residual projection `Q` (now written
`P_n` in the paper).

Proposition `prop:O3-sufficient` part (f) (the projection route, formerly
Proposition `prop:O3-sufficient` part (f)): for an O_S process the canonical semimetric is
`n⁻¹ ‖Q (a_t − a_s)‖²`, so (O3) follows from a decomposition of the
indicator increment into a column-space part and a small remainder,
because `Q G = 0` and `Q` is a contraction.

Remark `rem:projection-power`: an ordering constant within groups has
`a_t(u) ∈ col(G)`, so the oracle indicator process vanishes identically;
moreover `Q r = Q ε` and `H_S Q = 0`. -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped BigOperators Real

namespace ResidualProcesses
namespace ProjectionRemarks

open GeneralProjection LMMOracle LMMIndicatorOracle OrderingDomination LMMGlobalOracle

/-- The squared Euclidean norm of a coordinate vector. -/
theorem euclidean_norm_sq {n : ℕ} (v : Fin n → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖^2 = ∑ i, v i^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

/-- The quadratic form of `Q` is the squared norm of the projected vector. -/
theorem residual_quadratic_form {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin n) κ ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (residualMatrix G *ᵥ x) = ∑ i, (residualMatrix G *ᵥ x) i^2 := by
  rw [← projection_norm_sq_matrix,← residual_matrix_apply,euclidean_norm_sq]

/-- `Q` does not increase the sum of squares. -/
theorem residual_sum_sq_le {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin n) κ ℝ) (x : Fin n → ℝ) :
    ∑ i, (residualMatrix G *ᵥ x) i^2 ≤ ∑ i, x i^2 := by
  rw [← euclidean_norm_sq,← euclidean_norm_sq,residual_matrix_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (residual_projection_contracts G _) 2

/-- The indicator increment `a_t(u) − a_s(u)`, as a coordinate vector. -/
noncomputable def indicatorIncrement {n : ℕ} (u : Fin n → ℝ) (s t : ℝ) : Fin n → ℝ :=
  fun i ↦ threshold (u i) t-threshold (u i) s

/-- Proposition `prop:O3-sufficient` part (f), first display: for an O_S process,
`ρ_n^2(s,t) = n⁻¹ ‖Q_n (a_t(u) − a_s(u))‖²`. -/
theorem canonical_metric_sq_eq {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) (s t : ℝ) :
    (canonicalMetric G u s t)^2 =
      (n:ℝ)⁻¹*∑ i, (residualMatrix G *ᵥ indicatorIncrement u s t) i^2 := by
  rw [canonical_metric_matrix,residual_quadratic_form,div_eq_inv_mul]
  congr 1
  have hneg : (fun i ↦ threshold (u i) s-threshold (u i) t) = -indicatorIncrement u s t := by
    funext i
    simp only [indicatorIncrement,Pi.neg_apply,neg_sub]
  rw [hneg,Matrix.mulVec_neg]
  simp only [Pi.neg_apply,neg_sq]

/-- Proposition `prop:O3-sufficient` part (f), the decomposition route, pointwise: if the
indicator increment is `G γ + r`, the canonical semimetric is bounded by
the normalized remainder, because `Q G = 0` and `Q` is a contraction. -/
theorem canonical_metric_sq_le_remainder {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) (s t : ℝ)
    (γ : κ → ℝ) (r : Fin n → ℝ) (hdec : indicatorIncrement u s t = G *ᵥ γ+r) :
    (canonicalMetric G u s t)^2 ≤ (n:ℝ)⁻¹*∑ i, r i^2 := by
  rw [canonical_metric_sq_eq,hdec,Matrix.mulVec_add,Matrix.mulVec_mulVec,
    residual_matrix_annihilates,Matrix.zero_mulVec,zero_add]
  exact mul_le_mul_of_nonneg_left (residual_sum_sq_le G r) (inv_nonneg.2 (Nat.cast_nonneg n))

/-- Proposition `prop:O3-sufficient` part (f), the decomposition route with the paper's
bound `n⁻¹ ‖r‖² ≤ ρ_0²(s,t) + ζ`. -/
theorem decomposition_route {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) (ρ0 : ℝ → ℝ → ℝ) (ζ : ℝ) (s t : ℝ)
    (γ : κ → ℝ) (r : Fin n → ℝ) (hdec : indicatorIncrement u s t = G *ᵥ γ+r)
    (hr : (n:ℝ)⁻¹*∑ i, r i^2 ≤ (ρ0 s t)^2+ζ) :
    (canonicalMetric G u s t)^2 ≤ (ρ0 s t)^2+ζ :=
  (canonical_metric_sq_le_remainder G u s t γ r hdec).trans hr

/-- Proposition `prop:O3-sufficient` part (f) for a sequence of O_S processes: a
decomposition of every indicator increment with remainder controlled by a
fixed semimetric plus a small error gives the (O3) comparison. -/
theorem decomposition_comparison {Ω : Type*} [MeasurableSpace Ω]
    (d : PseudoMetricSpace ℝ) (N J : ℕ → ℕ)
    (G : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (u : (m : ℕ) → Ω → Fin (N m) → ℝ) (ζ : ℕ → Ω → ℝ)
    (hdec : ∀ n ω s t, ∃ (γ : Fin (J n) → ℝ) (r : Fin (N n) → ℝ),
      indicatorIncrement (u n ω) s t = G n ω *ᵥ γ+r ∧
      (N n:ℝ)⁻¹*∑ i, r i^2 ≤ (@dist ℝ d.toDist s t)^2+ζ n ω) :
    ∀ n ω s t, (canonicalMetric (G n ω) (u n ω) s t)^2 ≤ (@dist ℝ d.toDist s t)^2+ζ n ω := by
  intro n ω s t
  obtain ⟨γ,r,hγr,hr⟩ := hdec n ω s t
  exact decomposition_route (G n ω) (u n ω) (fun s t ↦ @dist ℝ d.toDist s t) (ζ n ω) s t
    γ r hγr hr

/-- Proposition `prop:O3-sufficient` part (f) packaged as the paper's global (O3): a
totally bounded semimetric, a nonnegative measurable error small in
probability, and the decomposition give `GlobalDomination`. -/
theorem decomposition_global_domination {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (d : PseudoMetricSpace ℝ)
    (htot : @TotallyBounded ℝ d.toUniformSpace Set.univ) (N J : ℕ → ℕ)
    (G : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (u : (m : ℕ) → Ω → Fin (N m) → ℝ) (ζ : ℕ → Ω → ℝ)
    (hζ0 : ∀ n ω, 0 ≤ ζ n ω) (hmζ : ∀ n, Measurable (ζ n))
    (hζ : StochasticBounds.Small P ζ)
    (hdec : ∀ n ω s t, ∃ (γ : Fin (J n) → ℝ) (r : Fin (N n) → ℝ),
      indicatorIncrement (u n ω) s t = G n ω *ᵥ γ+r ∧
      (N n:ℝ)⁻¹*∑ i, r i^2 ≤ (@dist ℝ d.toDist s t)^2+ζ n ω) :
    GlobalDomination P (fun n ω s t ↦ canonicalMetric (G n ω) (u n ω) s t) :=
  ⟨d,htot,ζ,hζ0,hmζ,hζ,decomposition_comparison d N J G u ζ hdec⟩

/-- Remark `rem:projection-power`: an indicator vector in `col(G)` is
annihilated by `Q`. -/
theorem residual_indicator_zero {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) (t : ℝ) (γ : κ → ℝ)
    (hγ : (fun i ↦ threshold (u i) t) = G *ᵥ γ) :
    residualMatrix G *ᵥ (fun i ↦ threshold (u i) t) = 0 := by
  rw [hγ,Matrix.mulVec_mulVec,residual_matrix_annihilates,Matrix.zero_mulVec]

/-- Remark `rem:projection-power`: with `a_t(u) ∈ col(G)`, the oracle
indicator process `W(t) = n^{-1/2} a_t(u)ᵀ Q z` vanishes for every mark
vector `Q z`, whatever `z` is, by symmetry of `Q`. -/
theorem indicator_process_zero {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) (t : ℝ) (γ : κ → ℝ)
    (hγ : (fun i ↦ threshold (u i) t) = G *ᵥ γ) (z : Fin n → ℝ) :
    indicatorProcess u (residualMatrix G *ᵥ z) t = 0 := by
  unfold indicatorProcess
  have hdot : ∑ i, threshold (u i) t*(residualMatrix G *ᵥ z) i =
      (fun i ↦ threshold (u i) t) ⬝ᵥ (residualMatrix G *ᵥ z) := rfl
  rw [hdot,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,residual_matrix_symmetric,
    residual_indicator_zero G u t γ hγ,zero_dotProduct,mul_zero]

/-- Remark `rem:projection-power` for the paper's standardized mark vector
`σ⁻¹ Q r`: the oracle indicator process vanishes. -/
theorem indicator_process_standardized_zero {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) (t : ℝ) (γ : κ → ℝ)
    (hγ : (fun i ↦ threshold (u i) t) = G *ᵥ γ) (σ : ℝ) (r : Fin n → ℝ) :
    indicatorProcess u ((σ⁻¹ • residualMatrix G) *ᵥ r) t = 0 := by
  rw [Matrix.smul_mulVec,← Matrix.mulVec_smul]
  exact indicator_process_zero G u t γ hγ _

/-- Remark `rem:projection-power` for the bounded oracle path: every
coordinate of the indicator path is zero. -/
theorem oracle_path_zero {I : Type*} {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) (tI : I → ℝ)
    (hγ : ∀ t, ∃ γ : κ → ℝ, (fun i ↦ threshold (u i) t) = G *ᵥ γ) (z : Fin n → ℝ) (i : I) :
    oraclePath tI u (residualMatrix G *ᵥ z) i = 0 := by
  rw [oracle_path_apply]
  obtain ⟨γ,hγ⟩ := hγ (tI i)
  exact indicator_process_zero G u (tI i) γ hγ z

/-- The 0/1 group-indicator design of a group map `g`. -/
noncomputable def groupDesign {n m : ℕ} (g : Fin n → Fin m) : Matrix (Fin n) (Fin m) ℝ :=
  fun i j ↦ if g i = j then 1 else 0

theorem group_design_mulVec {n m : ℕ} (g : Fin n → Fin m) (c : Fin m → ℝ) :
    groupDesign g *ᵥ c = fun i ↦ c (g i) := by
  funext i
  simp only [groupDesign,Matrix.mulVec,dotProduct,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- Remark `rem:projection-power`, the concrete sufficient condition: an
ordering constant within groups, `u i = c (g i)`, has indicator vector
`a_t(u) = G (threshold (c ·) t)` in the column space of the group design. -/
theorem group_constant_indicator_in_column_space {n m : ℕ} (g : Fin n → Fin m)
    (c : Fin m → ℝ) (u : Fin n → ℝ) (hu : ∀ i, u i = c (g i)) (t : ℝ) :
    (fun i ↦ threshold (u i) t) = groupDesign g *ᵥ (fun j ↦ threshold (c j) t) := by
  rw [group_design_mulVec]
  funext i
  rw [hu]

/-- The same condition in the form `u = G c`. -/
theorem group_design_ordering_indicator_in_column_space {n m : ℕ} (g : Fin n → Fin m)
    (c : Fin m → ℝ) (u : Fin n → ℝ) (hu : ∀ i, u i = (groupDesign g *ᵥ c) i) (t : ℝ) :
    (fun i ↦ threshold (u i) t) = groupDesign g *ᵥ (fun j ↦ threshold (c j) t) := by
  apply group_constant_indicator_in_column_space g c u _ t
  intro i
  rw [hu,group_design_mulVec]

/-- Remark `rem:projection-power`: random intercepts making the ordering
constant within each group kill the oracle indicator process for every
threshold and every mark vector, whatever the rank of `Q`. -/
theorem group_constant_indicator_process_zero {n m : ℕ} (g : Fin n → Fin m)
    (c : Fin m → ℝ) (u : Fin n → ℝ) (hu : ∀ i, u i = c (g i)) (t : ℝ) (z : Fin n → ℝ) :
    indicatorProcess u (residualMatrix (groupDesign g) *ᵥ z) t = 0 :=
  indicator_process_zero (groupDesign g) u t _
    (group_constant_indicator_in_column_space g c u hu t) z

/-- Remark `rem:projection-power`: `Q r = Q ε` when `r = ε + G b`. -/
theorem residual_shift {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (G : Matrix ι κ ℝ) (ε : ι → ℝ) (b : κ → ℝ) :
    residualMatrix G *ᵥ (ε+G *ᵥ b) = residualMatrix G *ᵥ ε := by
  rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,residual_matrix_annihilates,Matrix.zero_mulVec,
    add_zero]

/-- `Gᵀ Q = (Q G)ᵀ = 0`. -/
theorem transpose_residual_annihilates {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (G : Matrix ι κ ℝ) :
    G.transpose*residualMatrix G = 0 := by
  calc G.transpose*residualMatrix G = (residualMatrix G*G).transpose := by
        rw [Matrix.transpose_mul,residual_matrix_symmetric]
    _ = 0 := by rw [residual_matrix_annihilates,Matrix.transpose_zero]

theorem contribution_residual_annihilates {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) :
    contribution G Λ*residualMatrix G = 0 := by
  rw [contribution,Matrix.mul_assoc,transpose_residual_annihilates,Matrix.mul_zero]

/-- `V Q = Q` for `V = I + G Λ Gᵀ`. -/
theorem relative_covariance_residual {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) :
    relativeCovariance G Λ*residualMatrix G = residualMatrix G := by
  rw [relativeCovariance,Matrix.add_mul,Matrix.one_mul,contribution_residual_annihilates,
    add_zero]

/-- `V⁻¹ Q = Q` when `Λ` is positive semidefinite, so that `V` is invertible. -/
theorem relative_covariance_inv_residual {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ)
    (hΛ : Λ.PosSemidef) :
    (relativeCovariance G Λ)⁻¹*residualMatrix G = residualMatrix G := by
  have hinv : (relativeCovariance G Λ)⁻¹*relativeCovariance G Λ = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1
      (relative_covariance_posDef G Λ hΛ).isUnit)
  calc (relativeCovariance G Λ)⁻¹*residualMatrix G
      = (relativeCovariance G Λ)⁻¹*(relativeCovariance G Λ*residualMatrix G) := by
        rw [relative_covariance_residual]
    _ = residualMatrix G := by rw [← Matrix.mul_assoc,hinv,Matrix.one_mul]

/-- Remark `rem:projection-power`: `H_S Q = 0` for the BLUP hat matrix
`H_S = G Λ_S Gᵀ V⁻¹`, under the positive semidefiniteness of `Λ` used to
define the oracle. -/
theorem predictor_residual_annihilates {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (G : Matrix ι κ ℝ) (Λ ΛS : Matrix κ κ ℝ)
    (hΛ : Λ.PosSemidef) :
    predictor G Λ ΛS*residualMatrix G = 0 := by
  rw [predictor,Matrix.mul_assoc,relative_covariance_inv_residual G Λ hΛ,
    contribution_residual_annihilates]

end ProjectionRemarks
end ResidualProcesses
