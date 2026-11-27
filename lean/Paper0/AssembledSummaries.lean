import ResidualProcesses.LikelihoodSummaries

/-! **Lemma `lem:residual-space`, part (ii)** (sections/si-exact.tex), in the
printed generality: for every coefficient `γ` and every feasible covariance
`C = t I + Z G Zᵀ` (`t > 0`, `G ⪰ 0`).

Before this module the formal statements were at the GLS coefficient only
(`LikelihoodSummaries.profiled_quadratic_summary`, `ml_objective_summary`,
`reml_objective_summary` for a contrast basis, `partial_ordering_uses_summary`),
and the remark on the fits rested on the measurability of a composition
(`selected_fit_measurable`).

The summary is `LikelihoodSummaries.summary Z X y = (Π y, ‖R y‖²)`; it carries
the squared length, which generates the same σ-field as `‖R y‖`.

Proved here:
* `likelihood_split`: the printed identity (eq:likelihood-split) for every `γ`;
* `predicted_effects_uses_summary`: the predicted random effects
  `H Zᵀ C⁻¹ (y − Xγ)` depend on `y` only through `Π y`, for every `γ` and every
  `H` (the printed case is `H = G`);
* `ml_objective_uses_summary`: the Gaussian ML objective
  `log det C + (y − Xγ)ᵀ C⁻¹ (y − Xγ)` is, for every `γ`, an explicit function
  of the summary;
* `reml_objective_uses_summary`: so is the printed REML objective
  `log det C + log det(XᵀC⁻¹X) + min_γ (y − Xγ)ᵀ C⁻¹ (y − Xγ)`;
  `iInf_quadratic` shows that the minimum is attained at the GLS coefficient
  when `X` has full column rank;
* `ml_fits_uses_summary`, `reml_fits_uses_summary`: over any set of feasible
  covariance parameters the set of ML fits `(γ, G, t)` and the set of REML fits
  `(G, t)` are functions of the summary, so that a fit chosen from them by a
  rule that depends only on the summary is a function of the summary. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace P0.AssembledSummaries

open ResidualProcesses ResidualProcesses.ProjectedLikelihood ResidualProcesses.GeneralProjection
  ResidualProcesses.ProjectionGeometry ResidualProcesses.PredictionMatrices
  ResidualProcesses.LikelihoodSummaries

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

/-! ### The split and the predicted random effects, for every `γ` -/

/-- **Lemma `lem:residual-space`(ii), identity (eq:likelihood-split).**  For
every `γ` and every feasible `C = t I + Z G Zᵀ`,
`(y − Xγ)ᵀ C⁻¹ (y − Xγ) = (Πy − Xγ)ᵀ C⁻¹ (Πy − Xγ) + ‖Ry‖²/t`.

Combines `ProjectedLikelihood.residual_quadratic_decomposition` with
`ProjectedLikelihood.mean_projection_fixes_design` (`Π X = X`). -/
theorem likelihood_split (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (G : Matrix κ κ ℝ) (t : ℝ)
    (hG : G.PosSemidef) (ht : 0 < t) (γ : p → ℝ) (y : ι → ℝ) :
    (y - X *ᵥ γ) ⬝ᵥ ((covariance Z G t)⁻¹ *ᵥ (y - X *ᵥ γ)) =
      (meanProjection Z X *ᵥ y - X *ᵥ γ) ⬝ᵥ
          ((covariance Z G t)⁻¹ *ᵥ (meanProjection Z X *ᵥ y - X *ᵥ γ)) +
        sqNorm (noiseProjection Z X *ᵥ y) / t := by
  have hproj : meanProjection Z X *ᵥ (y - X *ᵥ γ) = meanProjection Z X *ᵥ y - X *ᵥ γ := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, (mean_projection_fixes_design Z X).2]
  rw [residual_quadratic_decomposition Z X G t hG ht γ y, hproj, add_comm]

/-- **Lemma `lem:residual-space`(ii), predicted random effects, for every `γ`.**
For every `γ`, every feasible `C` and every `H`, the vector
`H Zᵀ C⁻¹ (y − Xγ)` depends on `y` only through `Π y`; the printed predicted
random effects are the case `H = G`.

Combines `ProjectedLikelihood.inverse_noise` (`C⁻¹ R = t⁻¹ R`) with
`ProjectionGeometry.augmented_annihilates` (`R Z = 0`). -/
theorem predicted_effects_uses_summary (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G H : Matrix κ κ ℝ) (t : ℝ) (hG : G.PosSemidef) (ht : 0 < t) (γ : p → ℝ) (y : ι → ℝ) :
    (H * Z.transpose * (covariance Z G t)⁻¹) *ᵥ (y - X *ᵥ γ) =
      (H * Z.transpose * (covariance Z G t)⁻¹) *ᵥ ((summary Z X y).1 - X *ᵥ γ) := by
  have hz : Z.transpose * noiseProjection Z X = 0 := by
    have h := congrArg Matrix.transpose (augmented_annihilates Z X).1
    simpa only [Matrix.transpose_mul, residual_matrix_symmetric, Matrix.transpose_zero,
      noiseProjection] using h
  have hM : (H * Z.transpose * (covariance Z G t)⁻¹) * noiseProjection Z X = 0 := by
    rw [Matrix.mul_assoc, inverse_noise Z X G t hG ht, Matrix.mul_smul, Matrix.mul_assoc, hz,
      Matrix.mul_zero, smul_zero]
  have hy : y - X *ᵥ γ =
      (meanProjection Z X *ᵥ y - X *ᵥ γ) + noiseProjection Z X *ᵥ y := by
    simp only [meanProjection, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  change (H * Z.transpose * (covariance Z G t)⁻¹) *ᵥ (y - X *ᵥ γ) =
    (H * Z.transpose * (covariance Z G t)⁻¹) *ᵥ (meanProjection Z X *ᵥ y - X *ᵥ γ)
  conv_lhs => rw [hy]
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hM, Matrix.zero_mulVec, add_zero]

/-! ### The ML objective, for every `γ` -/

/-- The Gaussian ML objective `log det C + (y − Xγ)ᵀ C⁻¹ (y − Xγ)` (up to an
additive constant). -/
noncomputable def mlObjective (X : Matrix ι p ℝ) (C : Matrix ι ι ℝ) (γ : p → ℝ)
    (y : ι → ℝ) : ℝ :=
  Real.log C.det + (y - X *ᵥ γ) ⬝ᵥ (C⁻¹ *ᵥ (y - X *ᵥ γ))

/-- The ML objective as a function of the summary `s = (Πy, ‖Ry‖²)`. -/
noncomputable def mlCriterion (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (G : Matrix κ κ ℝ)
    (t : ℝ) (γ : p → ℝ) (s : (ι → ℝ) × ℝ) : ℝ :=
  Real.log (covariance Z G t).det +
    ((s.1 - X *ᵥ γ) ⬝ᵥ ((covariance Z G t)⁻¹ *ᵥ (s.1 - X *ᵥ γ)) + s.2 / t)

/-- **Lemma `lem:residual-space`(ii), the ML objective.**  For every `γ` and
every feasible `C`, the Gaussian ML objective depends on `y` only through the
summary `(Πy, ‖Ry‖²)`.  Follows from `likelihood_split`. -/
theorem ml_objective_uses_summary (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (G : Matrix κ κ ℝ)
    (t : ℝ) (hG : G.PosSemidef) (ht : 0 < t) (γ : p → ℝ) (y : ι → ℝ) :
    mlObjective X (covariance Z G t) γ y = mlCriterion Z X G t γ (summary Z X y) := by
  unfold mlObjective mlCriterion
  rw [likelihood_split Z X G t hG ht γ y]
  rfl

/-! ### The REML objective -/

/-- The printed REML objective
`log det C + log det(XᵀC⁻¹X) + min_γ (y − Xγ)ᵀ C⁻¹ (y − Xγ)` (up to an additive
constant), the minimum written as an infimum. -/
noncomputable def remlObjective (X : Matrix ι p ℝ) (C : Matrix ι ι ℝ) (y : ι → ℝ) : ℝ :=
  Real.log C.det + Real.log (GLSProjections.information X C).det +
    ⨅ γ : p → ℝ, (y - X *ᵥ γ) ⬝ᵥ (C⁻¹ *ᵥ (y - X *ᵥ γ))

/-- The REML objective as a function of the summary `s = (Πy, ‖Ry‖²)`. -/
noncomputable def remlCriterion (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (G : Matrix κ κ ℝ)
    (t : ℝ) (s : (ι → ℝ) × ℝ) : ℝ :=
  Real.log (covariance Z G t).det +
      Real.log (GLSProjections.information X (covariance Z G t)).det +
    ⨅ γ : p → ℝ, ((s.1 - X *ᵥ γ) ⬝ᵥ ((covariance Z G t)⁻¹ *ᵥ (s.1 - X *ᵥ γ)) + s.2 / t)

/-- **Lemma `lem:residual-space`(ii), the REML objective.**  For every feasible
`C`, the printed REML objective depends on `y` only through the summary
`(Πy, ‖Ry‖²)`.  Follows from `likelihood_split` under the infimum. -/
theorem reml_objective_uses_summary (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (t : ℝ) (hG : G.PosSemidef) (ht : 0 < t) (y : ι → ℝ) :
    remlObjective X (covariance Z G t) y = remlCriterion Z X G t (summary Z X y) := by
  unfold remlObjective remlCriterion
  congr 1
  apply iInf_congr
  intro γ
  rw [likelihood_split Z X G t hG ht γ y]
  rfl

/-- For a design of full column rank and a positive definite `C`, the minimum
over `γ` in the REML objective is attained at the GLS coefficient
(from `ProjectedLikelihood.gls_quadratic_minimum`). -/
theorem iInf_quadratic (X : Matrix ι p ℝ) (C : Matrix ι ι ℝ)
    (hX : Function.Injective X.mulVec) (hC : C.PosDef) (y : ι → ℝ) :
    ⨅ γ : p → ℝ, (y - X *ᵥ γ) ⬝ᵥ (C⁻¹ *ᵥ (y - X *ᵥ γ)) =
      (y - X *ᵥ (GLSProjections.estimator X C *ᵥ y)) ⬝ᵥ
        (C⁻¹ *ᵥ (y - X *ᵥ (GLSProjections.estimator X C *ᵥ y))) := by
  have h : IsLeast (Set.range fun γ : p → ℝ ↦ (y - X *ᵥ γ) ⬝ᵥ (C⁻¹ *ᵥ (y - X *ᵥ γ)))
      ((y - X *ᵥ (GLSProjections.estimator X C *ᵥ y)) ⬝ᵥ
        (C⁻¹ *ᵥ (y - X *ᵥ (GLSProjections.estimator X C *ᵥ y)))) :=
    ⟨⟨_, rfl⟩, by rintro _ ⟨γ, rfl⟩; exact gls_quadratic_minimum X C hX hC y γ⟩
  exact h.csInf_eq

/-- With a design of full column rank, the printed REML objective is
`log det C + log det(XᵀC⁻¹X)` plus the summary quadratic of
`LikelihoodSummaries.profiled_quadratic_summary`. -/
theorem reml_objective_profiled (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (G : Matrix κ κ ℝ)
    (t : ℝ) (hX : Function.Injective X.mulVec) (hG : G.PosSemidef) (ht : 0 < t)
    (y : ι → ℝ) :
    remlObjective X (covariance Z G t) y =
      Real.log (covariance Z G t).det +
          Real.log (GLSProjections.information X (covariance Z G t)).det +
        summaryQuadratic Z X G t (summary Z X y) := by
  unfold remlObjective
  rw [iInf_quadratic X _ hX (covariance_posDef Z G t hG ht) y,
    profiled_quadratic_summary Z X G t hG ht y]

/-! ### The fits are functions of the summary -/

/-- The ML fits over a set `F` of covariance parameters `(G, t)`: the triples
`(γ, G, t)` with `(G, t) ∈ F` that minimise the ML objective at the response
`y`. -/
def mlFits (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (F : Set (Matrix κ κ ℝ × ℝ))
    (y : ι → ℝ) : Set ((p → ℝ) × (Matrix κ κ ℝ × ℝ)) :=
  {θ | θ.2 ∈ F ∧ ∀ θ' : (p → ℝ) × (Matrix κ κ ℝ × ℝ), θ'.2 ∈ F →
    mlObjective X (covariance Z θ.2.1 θ.2.2) θ.1 y ≤
      mlObjective X (covariance Z θ'.2.1 θ'.2.2) θ'.1 y}

/-- The minimisers of the ML criterion at a value `s` of the summary. -/
def mlFitsOf (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (F : Set (Matrix κ κ ℝ × ℝ))
    (s : (ι → ℝ) × ℝ) : Set ((p → ℝ) × (Matrix κ κ ℝ × ℝ)) :=
  {θ | θ.2 ∈ F ∧ ∀ θ' : (p → ℝ) × (Matrix κ κ ℝ × ℝ), θ'.2 ∈ F →
    mlCriterion Z X θ.2.1 θ.2.2 θ.1 s ≤ mlCriterion Z X θ'.2.1 θ'.2.2 θ'.1 s}

/-- **Lemma `lem:residual-space`(ii), the ML fit.**  Over any set `F` of
feasible covariance parameters, the set of ML fits at `y` is a function of the
summary `(Πy, ‖Ry‖²)`.  Follows from `ml_objective_uses_summary`. -/
theorem ml_fits_uses_summary (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (F : Set (Matrix κ κ ℝ × ℝ)) (hF : ∀ θ ∈ F, θ.1.PosSemidef ∧ 0 < θ.2) (y : ι → ℝ) :
    mlFits Z X F y = mlFitsOf Z X F (summary Z X y) := by
  ext θ
  constructor
  · rintro ⟨hθ, h⟩
    refine ⟨hθ, fun θ' hθ' ↦ ?_⟩
    rw [← ml_objective_uses_summary Z X _ _ (hF _ hθ).1 (hF _ hθ).2,
      ← ml_objective_uses_summary Z X _ _ (hF _ hθ').1 (hF _ hθ').2]
    exact h θ' hθ'
  · rintro ⟨hθ, h⟩
    refine ⟨hθ, fun θ' hθ' ↦ ?_⟩
    rw [ml_objective_uses_summary Z X _ _ (hF _ hθ).1 (hF _ hθ).2,
      ml_objective_uses_summary Z X _ _ (hF _ hθ').1 (hF _ hθ').2]
    exact h θ' hθ'

/-- The REML fits over a set `F` of covariance parameters `(G, t)`. -/
def remlFits (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (F : Set (Matrix κ κ ℝ × ℝ))
    (y : ι → ℝ) : Set (Matrix κ κ ℝ × ℝ) :=
  {θ | θ ∈ F ∧ ∀ θ' ∈ F,
    remlObjective X (covariance Z θ.1 θ.2) y ≤ remlObjective X (covariance Z θ'.1 θ'.2) y}

/-- The minimisers of the REML criterion at a value `s` of the summary. -/
def remlFitsOf (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (F : Set (Matrix κ κ ℝ × ℝ))
    (s : (ι → ℝ) × ℝ) : Set (Matrix κ κ ℝ × ℝ) :=
  {θ | θ ∈ F ∧ ∀ θ' ∈ F, remlCriterion Z X θ.1 θ.2 s ≤ remlCriterion Z X θ'.1 θ'.2 s}

/-- **Lemma `lem:residual-space`(ii), the REML fit.**  Over any set `F` of
feasible covariance parameters, the set of REML fits at `y` is a function of
the summary `(Πy, ‖Ry‖²)`.  Follows from `reml_objective_uses_summary`. -/
theorem reml_fits_uses_summary (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (F : Set (Matrix κ κ ℝ × ℝ)) (hF : ∀ θ ∈ F, θ.1.PosSemidef ∧ 0 < θ.2) (y : ι → ℝ) :
    remlFits Z X F y = remlFitsOf Z X F (summary Z X y) := by
  ext θ
  constructor
  · rintro ⟨hθ, h⟩
    refine ⟨hθ, fun θ' hθ' ↦ ?_⟩
    rw [← reml_objective_uses_summary Z X _ _ (hF _ hθ).1 (hF _ hθ).2,
      ← reml_objective_uses_summary Z X _ _ (hF _ hθ').1 (hF _ hθ').2]
    exact h θ' hθ'
  · rintro ⟨hθ, h⟩
    refine ⟨hθ, fun θ' hθ' ↦ ?_⟩
    rw [reml_objective_uses_summary Z X _ _ (hF _ hθ).1 (hF _ hθ).2,
      reml_objective_uses_summary Z X _ _ (hF _ hθ').1 (hF _ hθ').2]
    exact h θ' hθ'

end P0.AssembledSummaries
