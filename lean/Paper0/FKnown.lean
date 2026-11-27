import Paper0.TildeCalibration
import ResidualProcesses.WeakRankCalibration

/-! **Proposition `prop:F-known` (= main-text `prop:F-known-main`): the fixed-part test with
known covariance is exact at every `n`.**

Model `y = Xβ + σ V^{1/2} e`, `e ~ N(0, I_n)`, for a fixed design `X` (any `n`, `p`, any rank).
The oracle test whitens with `V^{-1/2}` and scales with the true `σ`. In Lean the whitener and the
root are any matrices `Wh`, `Vr` with `Wh Vr = I` (so `Wh = V^{-1/2}`, `Vr = V^{1/2}` is the
case of the paper). With `X̃ = Wh X`, `H` the orthogonal projection onto `col X̃` and `R = I − H`
(`noiseProjection X̃ ∅`, `meanProjection X̃ ∅ = H`):

* the oracle primary marks are `σ⁻¹ R Wh y = R e` (identity for every outcome);
* `R e` is independent of `H Wh y` and has the law of `R ξ`, `ξ ~ N(0, I)`, that is `N(0, I − H)`;
* jointly with `B` independent draws, `(H Wh y, R e, R ξ_1, …, R ξ_B)` has the law
  `law(H Wh y) ⊗ N(0, I − H)^{B+1}`: given `H Wh y` the `B + 1` mark vectors are i.i.d.;
* the GLS estimate `β̂(V) = (X̃ᵀX̃)⁻¹X̃ᵀ Wh y` depends on the data only through `H Wh y`
  (`gls_through_mean`), so orderings and relative scales that are functions of `β̂(V)` are
  functions of `H Wh y`; the statistic map `S` is any measurable function of `(H Wh y, marks)`;
* hence the `(B+1) × J` array of statistics is row-exchangeable, and the single-column and
  minimum-`p` values satisfy the bounds of `prop:finite-rank-main`
  (`WeakRankCalibration.minp_exchangeable`): `P(p̂ ≤ α) ≤ ⌊α(B+1)⌋/(B+1)`, and without ties
  within a column `P(p̂ ≤ α) ≥ max{0, ⌊α(B+1)⌋ + 1 − J}/(B+1)` (equality for one column).

This is conditioning on `H Wh y`, which generates the same information as `β̂(V)` when `X` has
full column rank (`H Wh y = X̃ β̂(V)`).
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace P0
namespace FKnown

open ResidualProcesses ProjectedLikelihood LikelihoodSummaries GaussianSubspaces PredictionMatrices
  RandomLMMKernels GeneralProjection TildeCalibration DataDrivenRanks FiniteRankCalibration

set_option linter.unusedSectionVars false

variable {n p : ℕ}

/-- `X̃ᵀ z = X̃ᵀ H z`: the GLS estimate `(X̃ᵀX̃)⁻¹X̃ᵀ z` with `z = Wh y` is a function of `H z`. -/
theorem gls_through_mean (Xt : Matrix (Fin n) (Fin p) ℝ) (z : Fin n → ℝ) :
    Xt.transpose *ᵥ z = Xt.transpose *ᵥ (meanProjection Xt (noFixed n) *ᵥ z) := by
  have hR : Xt.transpose*noiseProjection Xt (noFixed n) = 0 := by
    have h := (ProjectionGeometry.augmented_annihilates Xt (noFixed n)).1
    have h2 := congrArg Matrix.transpose h
    rwa [Matrix.transpose_mul,residual_matrix_symmetric,Matrix.transpose_zero] at h2
  rw [meanProjection,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_sub,Matrix.mulVec_mulVec,
    hR,Matrix.zero_mulVec,sub_zero]

/-- **Proposition `prop:F-known`, formal.** -/
theorem F_known {Ω J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Matrix (Fin n) (Fin p) ℝ) (Wh Vr : Matrix (Fin n) (Fin n) ℝ) (hWV : Wh*Vr = 1)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : σ ≠ 0) (e : Ω → Fin n → ℝ) (hme : Measurable e)
    (he : HasLaw e (standardNormalLaw (Fin n)) P)
    (S : (Fin n → ℝ) × (Fin n → ℝ) → J → ℝ) (hS : Measurable S) (B : ℕ) :
    let y := fun ω ↦ X *ᵥ β+σ • (Vr *ᵥ e ω)
    let R := noiseProjection (Wh*X) (noFixed n)
    let H := meanProjection (Wh*X) (noFixed n)
    let v := fun ω ↦ H *ᵥ (Wh *ᵥ y ω)
    let marks := fun ω ↦ σ⁻¹ • (R *ᵥ (Wh *ᵥ y ω))
    let ν := (standardNormalLaw (Fin n)).map (fun z ↦ R *ᵥ z)
    let μ := (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin n)))).map
      (fun x ↦ (Fin.cons (S (v x.1,marks x.1)) (fun b ↦ S (v x.1,R *ᵥ x.2 b)) : Fin (B+1) → J → ℝ))
    (∀ ω, marks ω = R *ᵥ e ω) ∧
    P.map (fun ω ↦ (v ω,marks ω)) = (P.map v).prod ν ∧
    (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin n)))).map
      (fun x ↦ (v x.1,(Fin.cons (marks x.1) (fun b ↦ R *ᵥ x.2 b) : Fin (B+1) → Fin n → ℝ))) =
      (P.map v).prod (Measure.pi (fun _ : Fin (B+1) ↦ ν)) ∧
    (∀ π : Equiv.Perm (Fin (B+1)), μ.map (fun V ↦ V ∘ π) = μ) ∧
    ∀ α : ℝ, 0 ≤ α → α < 1 →
      μ.real {V | (rank (scaleScore V) 0 : ℝ)/(B+1 : ℕ) ≤ α} ≤
        (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ) ∧
      ((∀ᵐ V ∂μ, ∀ j, Function.Injective (fun b ↦ V b j)) →
        max 0 ((⌊α*(B+1 : ℕ)⌋₊ : ℝ)+1-Fintype.card J)/(B+1 : ℕ) ≤
          μ.real {V | (rank (scaleScore V) 0 : ℝ)/(B+1 : ℕ) ≤ α}) := by
  intro y R H v marks ν μ
  -- the whitened response
  have hz : ∀ ω, Wh *ᵥ y ω = (Wh*X) *ᵥ β+σ • e ω := by
    intro ω
    simp only [y,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,hWV,Matrix.one_mulVec]
  have hmarks : ∀ ω, marks ω = R *ᵥ e ω := by
    intro ω
    simp only [marks,hz,R,projected_combined,smul_smul,inv_mul_cancel₀ hσ,one_smul]
  have hv : ∀ ω, v ω = meanProjection (Wh*X) (noFixed n) *ᵥ
      ((noFixed n) *ᵥ 0+(Wh*X) *ᵥ (fun _ ↦ β) ω+σ • e ω) := by
    intro ω
    simp only [v,H,hz,Matrix.mulVec_zero,zero_add]
  -- independence of `H Wh y` and `R e`
  have hind0 := mixed_model_coordinates_independent (Wh*X) (noFixed n) 0 σ (fun _ ↦ β) e
    measurable_const hme he (indepFun_const_left _ _)
  have hRe : ∀ z : Fin n → ℝ, R *ᵥ z =
      noiseBasis (Wh*X) (noFixed n) *ᵥ (coordinates (Wh*X) (noFixed n) z).ofLp := by
    intro z
    rw [coordinates,WithLp.ofLp_toLp,Matrix.mulVec_mulVec,noise_basis_spans]
  have hg : Measurable (fun c : EuclideanSpace ℝ (Fin (noiseDimension (Wh*X) (noFixed n))) ↦
      noiseBasis (Wh*X) (noFixed n) *ᵥ c.ofLp) := by fun_prop
  have hind : IndepFun v marks P := by
    have h := hind0.comp measurable_id hg
    have he1 : v = (fun ω ↦ meanProjection (Wh*X) (noFixed n) *ᵥ
        ((noFixed n) *ᵥ 0+(Wh*X) *ᵥ (fun _ ↦ β) ω+σ • e ω)) := funext hv
    have he2 : marks = (fun ω ↦ noiseBasis (Wh*X) (noFixed n) *ᵥ
        (coordinates (Wh*X) (noFixed n) (e ω)).ofLp) := by
      funext ω
      rw [hmarks,hRe]
    rw [he1,he2]
    exact h
  have hmv : Measurable v := by
    have : Measurable y := by dsimp only [y]; fun_prop
    dsimp only [v]
    fun_prop
  have hmm : Measurable marks := by
    have : Measurable y := by dsimp only [y]; fun_prop
    dsimp only [marks]
    fun_prop
  have hRm : Measurable (fun z : Fin n → ℝ ↦ R *ᵥ z) := by fun_prop
  have hlaw : P.map marks = ν := by
    have : marks = (fun z ↦ R *ᵥ z) ∘ e := funext hmarks
    rw [this,← Measure.map_map hRm hme,he.map_eq]
  have hpair : P.map (fun ω ↦ (v ω,marks ω)) = (P.map v).prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hmv.aemeasurable hmm.aemeasurable).mp hind,hlaw]
  -- the `B+1` mark vectors are i.i.d. given `H Wh y`
  have hpi : (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin n))).map
      (fun ξ b ↦ R *ᵥ ξ b) = Measure.pi (fun _ : Fin B ↦ ν) :=
    Measure.pi_map_pi (fun _ ↦ hRm.aemeasurable)
  have hsucc := (measurePreserving_piFinSuccAbove (fun _ : Fin (B+1) ↦ ν) 0).symm
  have hfun : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (B+1) ↦ Fin n → ℝ) 0).symm :
      (Fin n → ℝ) × (Fin B → Fin n → ℝ) → Fin (B+1) → Fin n → ℝ) =
      (fun q ↦ (Fin.cons q.1 q.2 : Fin (B+1) → Fin n → ℝ)) := by
    funext q
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_zero]
    rfl
  have hc : Measurable (fun q : (Fin n → ℝ) × (Fin B → Fin n → ℝ) ↦
      (Fin.cons q.1 q.2 : Fin (B+1) → Fin n → ℝ)) := by
    rw [← hfun]
    exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (B+1) ↦ Fin n → ℝ) 0).symm.measurable
  have hcons : (ν.prod (Measure.pi (fun _ : Fin B ↦ ν))).map
      (fun q ↦ (Fin.cons q.1 q.2 : Fin (B+1) → Fin n → ℝ)) = Measure.pi (fun _ : Fin (B+1) ↦ ν) := by
    rw [← hfun]
    exact hsucc.map_eq
  have hmξ : Measurable (fun (ξ : Fin B → Fin n → ℝ) b ↦ R *ᵥ ξ b) :=
    Measurable.of_eval (fun b ↦ hRm.comp (measurable_pi_apply b))
  have hf1 : Measurable (fun x : Ω × (Fin B → Fin n → ℝ) ↦
      ((v x.1,marks x.1),fun b ↦ R *ᵥ x.2 b)) :=
    ((hmv.prodMk hmm).comp measurable_fst).prodMk (hmξ.comp measurable_snd)
  have h1 : (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin n)))).map
      (fun x ↦ ((v x.1,marks x.1),fun b ↦ R *ᵥ x.2 b)) =
      ((P.map v).prod ν).prod (Measure.pi (fun _ : Fin B ↦ ν)) := by
    rw [← hpair,← hpi,Measure.map_prod_map _ _ (hmv.prodMk hmm) hmξ]
    rfl
  have hjoint : (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin n)))).map
      (fun x ↦ (v x.1,(Fin.cons (marks x.1) (fun b ↦ R *ᵥ x.2 b) : Fin (B+1) → Fin n → ℝ))) =
      (P.map v).prod (Measure.pi (fun _ : Fin (B+1) ↦ ν)) := by
    have hcomp : (fun x : Ω × (Fin B → Fin n → ℝ) ↦
        (v x.1,(Fin.cons (marks x.1) (fun b ↦ R *ᵥ x.2 b) : Fin (B+1) → Fin n → ℝ))) =
        (Prod.map id (fun q : (Fin n → ℝ) × (Fin B → Fin n → ℝ) ↦
          (Fin.cons q.1 q.2 : Fin (B+1) → Fin n → ℝ))) ∘ MeasurableEquiv.prodAssoc ∘
        (fun x ↦ ((v x.1,marks x.1),fun b ↦ R *ᵥ x.2 b)) := rfl
    rw [hcomp,← Measure.map_map (measurable_id.prodMap hc)
      (MeasurableEquiv.prodAssoc.measurable.comp hf1),
      ← Measure.map_map MeasurableEquiv.prodAssoc.measurable hf1,h1,Measure.prodAssoc_prod,
      ← Measure.map_prod_map _ _ measurable_id hc,Measure.map_id,hcons]
  -- the statistic array
  let G := fun z : (Fin n → ℝ) × (Fin (B+1) → Fin n → ℝ) ↦ (fun b ↦ S (z.1,z.2 b) : Fin (B+1) → J → ℝ)
  have hG : Measurable G :=
    Measurable.of_eval (fun b ↦ hS.comp (measurable_fst.prodMk ((measurable_pi_apply b).comp measurable_snd)))
  have hμ : μ = ((P.map v).prod (Measure.pi (fun _ : Fin (B+1) ↦ ν))).map G := by
    have hJ : Measurable (fun x : Ω × (Fin B → Fin n → ℝ) ↦
        (v x.1,(Fin.cons (marks x.1) (fun b ↦ R *ᵥ x.2 b) : Fin (B+1) → Fin n → ℝ))) :=
      (measurable_id.prodMap hc).comp (MeasurableEquiv.prodAssoc.measurable.comp hf1)
    rw [← hjoint,Measure.map_map hG hJ]
    dsimp only [μ]
    congr 1
    funext x b
    refine Fin.cases ?_ (fun j ↦ ?_) b <;> rfl
  have hex : ∀ π : Equiv.Perm (Fin (B+1)), μ.map (fun V ↦ V ∘ π) = μ := by
    intro π
    have hπ : Measurable (fun V : Fin (B+1) → J → ℝ ↦ V ∘ π) := by fun_prop
    have hπ' : Measurable (fun ms : Fin (B+1) → Fin n → ℝ ↦ ms ∘ π) := by fun_prop
    have hcomm : (fun V : Fin (B+1) → J → ℝ ↦ V ∘ π) ∘ G = G ∘ Prod.map id (fun ms ↦ ms ∘ π) := rfl
    rw [hμ,Measure.map_map hπ hG,hcomm,← Measure.map_map hG (measurable_id.prodMap hπ'),
      ← Measure.map_prod_map _ _ measurable_id hπ',Measure.map_id,iid_exchangeable]
  have : IsProbabilityMeasure μ := by
    rw [hμ]
    infer_instance
  refine ⟨hmarks,hpair,hjoint,hex,fun α hα0 hα1 ↦ ?_⟩
  exact WeakRankCalibration.minp_exchangeable B μ hex hα0 hα1

end FKnown
end P0
