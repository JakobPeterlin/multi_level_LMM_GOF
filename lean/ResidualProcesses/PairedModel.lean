import ResidualProcesses.PairedMatrixLimit
import ResidualProcesses.PairedSampling
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! Conditions (M1)–(M2) for the paired example (the former (M3) is now
part of the model text). The design has full
column rank, the random-intercept design has an explicit Moore–Penrose
inverse, the covariance is `σ² V = σ² (I + D₁ G Gᵀ)` with `σ² = 2w` and
`D₁ = (v−w)/(2w) = τ²/σ²`, and the fixed-effect residual `r = Y − Xβ` has
the law `N(0, σ² V)`. The last fact is derived from the primitive
independent random intercepts and observation errors. -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal ENNReal BigOperators

namespace ResidualProcesses
namespace PairedModel

open PairedMatrices PairedMatrixLimit

/-- The error attached to row `(k,j)`: `ε_{j,+}` for `k = 0`, `ε_{j,-}` for `k = 1`. -/
def errorIndex (k : Fin 2) : Fin 3 := if k = 0 then 1 else 2

theorem error_index_ne_zero (k : Fin 2) : errorIndex k ≠ 0 := by
  fin_cases k <;> decide

theorem error_index_injective {k k' : Fin 2} (h : errorIndex k = errorIndex k') : k = k' := by
  fin_cases k <;> fin_cases k' <;> first | rfl | exact absurd h (by decide)

/-- `r_{j,±} = B_j + ε_{j,±}`. -/
theorem residual_apply {Ω : Type*} (X : ℕ × Fin 3 → Ω → ℝ) (a β : ℝ) (m : ℕ) (ω : Ω)
    (k : Fin 2) (j : Fin m) :
    let M := fun j ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)
    let D := fun j ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)
    (observations M D m ω-design m *ᵥ ![a,β]) (k,j) = X (j.val,0) ω+X (j.val,errorIndex k) ω := by
  intro M D
  obtain ⟨h0,h1⟩ := original_observations X a β m ω j
  rw [Pi.sub_apply,design_mulVec]
  have e0 : errorIndex 0 = 1 := by decide
  have e1 : errorIndex 1 = 2 := by decide
  fin_cases k
  · simp only [Fin.zero_eta,Matrix.cons_val_zero]
    rw [h0,e0]
    ring
  · simp only [Fin.mk_one,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    rw [h1,e1]
    ring

/-- **Conditions (M1)–(M2) for the paired example.** -/
theorem paired_model_conditions
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ × Fin 3 → Ω → ℝ) (hX : ∀ p, Measurable (X p)) (hi : iIndepFun X P)
    (b e : ℝ≥0) (hB : ∀ j, HasLaw (X (j,0)) (gaussianReal 0 b) P)
    (hplus : ∀ j, HasLaw (X (j,1)) (gaussianReal 0 e) P)
    (hminus : ∀ j, HasLaw (X (j,2)) (gaussianReal 0 e) P) (a β : ℝ) (m : ℕ) :
    let v : ℝ≥0 := b+e/2
    let w : ℝ≥0 := e/2
    let M := fun j ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)
    let D := fun j ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)
    let r := fun ω ↦ observations M D m ω-design m *ᵥ ![a,β]
    -- (M1): full column rank of the fixed-effect design; explicit Moore–Penrose group inverse
    (m ≠ 0 → Function.Injective (fun c : Fin 2 → ℝ ↦ design m *ᵥ c)) ∧
    (groupDesign m*groupInverse m*groupDesign m = groupDesign m ∧
      groupInverse m*groupDesign m*groupInverse m = groupInverse m ∧
      (groupDesign m*groupInverse m).transpose = groupDesign m*groupInverse m ∧
      (groupInverse m*groupDesign m).transpose = groupInverse m*groupDesign m) ∧
    -- the covariance σ² V = σ² (I + D₁ G Gᵀ)
    covariance m v w = (2*(w:ℝ)) • (1 : Matrix (Row m) (Row m) ℝ)+
      ((v:ℝ)-w) • (groupDesign m*(groupDesign m).transpose) ∧
    -- (M2): the fixed-effect residual has the law N(0, σ² V)
    HasGaussianLaw r P ∧ (∀ i, (∫ ω, r ω i ∂P) = 0) ∧
    (∀ i k, cov[fun ω ↦ r ω i,fun ω ↦ r ω k;P] = covariance m v w i k) := by
  intro v w M D r
  obtain ⟨hpen1,hpen2,hpen3,hpen4⟩ := group_penrose_equations m
  have hrapp (ω : Ω) (k : Fin 2) (j : Fin m) :
      r ω (k,j) = X (j.val,0) ω+X (j.val,errorIndex k) ω := residual_apply X a β m ω k j
  -- joint Gaussianity from independence of the primitive array
  let V : Ω → Fin m × Fin 3 → ℝ := fun ω p ↦ X (p.1.val,p.2) ω
  have hG (p : ℕ × Fin 3) : HasGaussianLaw (X p) P := by
    rcases p with ⟨j,i⟩
    fin_cases i
    · exact (hB j).hasGaussianLaw
    · exact (hplus j).hasGaussianLaw
    · exact (hminus j).hasGaussianLaw
  have hinj : Function.Injective (fun p : Fin m × Fin 3 ↦ (p.1.val,p.2)) := by
    rintro ⟨j,i⟩ ⟨j',i'⟩ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp [h.1,h.2]
  have hV : HasGaussianLaw V P :=
    iIndepFun.hasGaussianLaw (X := fun p : Fin m × Fin 3 ↦ X (p.1.val,p.2))
      (fun p ↦ hG _) (hi.precomp hinj)
  have hVm : Measurable V := measurable_pi_iff.mpr (fun p ↦ hX _)
  let L : (Fin m × Fin 3 → ℝ) →ₗ[ℝ] (Row m → ℝ) :=
    { toFun := fun x i ↦ x (i.2,0)+x (i.2,errorIndex i.1)
      map_add' := fun x y ↦ by ext i; simp only [Pi.add_apply]; ring
      map_smul' := fun c x ↦ by ext i; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  let Lc := LinearMap.toContinuousLinearMap L
  have hrL : r = fun ω ↦ Lc (V ω) := by
    funext ω
    ext ⟨k,j⟩
    rw [hrapp]
    rfl
  have hrG : HasGaussianLaw r P := by
    have := hV.isGaussian_map
    refine ⟨?_,?_⟩
    · rw [hrL]
      exact (Lc.continuous.measurable.comp hVm).aemeasurable
    · rw [hrL,show (fun ω ↦ Lc (V ω)) = Lc ∘ V from rfl,
        ← Measure.map_map Lc.continuous.measurable hVm]
      infer_instance
  -- moments of the primitive coordinates
  have hmem (p : ℕ × Fin 3) : MemLp (X p) 2 P := (hG p).memLp_two
  have hmean0 (p : ℕ × Fin 3) : (∫ ω, X p ω ∂P) = 0 := by
    rcases p with ⟨j,i⟩
    fin_cases i
    · have h := (hB j).integral_eq
      simp only [integral_id_gaussianReal] at h
      exact h
    · have h := (hplus j).integral_eq
      simp only [integral_id_gaussianReal] at h
      exact h
    · have h := (hminus j).integral_eq
      simp only [integral_id_gaussianReal] at h
      exact h
  have hcovX (p q : ℕ × Fin 3) :
      cov[X p,X q;P] = if p = q then Var[X p;P] else 0 := by
    by_cases hpq : p = q
    · subst hpq
      rw [if_pos rfl,covariance_self (hX p).aemeasurable]
    · rw [if_neg hpq]
      exact (hi.indepFun hpq).covariance_eq_zero (hmem p) (hmem q)
  have hvar0 (j : ℕ) : Var[X (j,0);P] = (b:ℝ) := by rw [(hB j).variance_eq]; simp
  have hvarE (j : ℕ) (k : Fin 2) : Var[X (j,errorIndex k);P] = (e:ℝ) := by
    fin_cases k
    · have e0 : errorIndex 0 = 1 := by decide
      simp only [Fin.zero_eta]
      rw [e0,(hplus j).variance_eq]; simp
    · have e1 : errorIndex 1 = 2 := by decide
      simp only [Fin.mk_one]
      rw [e1,(hminus j).variance_eq]; simp
  refine ⟨design_injective m,⟨hpen1,hpen2,hpen3,hpen4⟩,?_,hrG,?_,?_⟩
  · rw [covariance_decomposition,randomCovariance]
  · rintro ⟨k,j⟩
    simp only [hrapp]
    rw [integral_add ((hmem _).integrable (by norm_num)) ((hmem _).integrable (by norm_num)),
      hmean0,hmean0,add_zero]
  · rintro ⟨k,j⟩ ⟨k',j'⟩
    have hfun (k : Fin 2) (j : Fin m) :
        (fun ω ↦ r ω (k,j)) = X (j.val,0)+X (j.val,errorIndex k) := by
      funext ω
      rw [hrapp]
      rfl
    rw [hfun,hfun,covariance_add_left (hmem _) (hmem _) ((hmem _).add (hmem _)),
      covariance_add_right (hmem _) (hmem _) (hmem _),
      covariance_add_right (hmem _) (hmem _) (hmem _),hcovX,hcovX,hcovX,hcovX]
    have hrhs : PairedMatrices.covariance m v w (k,j) (k',j') =
        if j = j' then covarianceBlock v w k k' else 0 := by
      simp only [PairedMatrices.covariance,Matrix.blockDiagonal_apply]
    rw [hrhs]
    by_cases hjj : j = j'
    · subst hjj
      have h1 : ((j.val,(0:Fin 3)) = (j.val,errorIndex k')) ↔ False :=
        ⟨fun h ↦ error_index_ne_zero k' (Prod.mk.inj h).2.symm,False.elim⟩
      have h2 : ((j.val,errorIndex k) = (j.val,(0:Fin 3))) ↔ False :=
        ⟨fun h ↦ error_index_ne_zero k (Prod.mk.inj h).2,False.elim⟩
      have h3 : ((j.val,errorIndex k) = (j.val,errorIndex k')) ↔ k = k' :=
        ⟨fun h ↦ error_index_injective (Prod.mk.inj h).2,fun h ↦ h ▸ rfl⟩
      simp only [h1,h2,h3,if_true,ite_true,if_false,ite_false,hvar0,add_zero,zero_add]
      have hv : (v:ℝ) = b+e/2 := by simp [v]
      have hw : (w:ℝ) = e/2 := by simp [w]
      fin_cases k <;> fin_cases k'
      · simp [covarianceBlock,hvarE,hv,hw]; ring
      · simp [covarianceBlock,hv,hw]
      · simp [covarianceBlock,hv,hw]
      · simp [covarianceBlock,hvarE,hv,hw]; ring
    · have hval : j.val ≠ j'.val := fun h ↦ hjj (Fin.ext h)
      simp [hval,hjj]

end PairedModel
end ResidualProcesses
