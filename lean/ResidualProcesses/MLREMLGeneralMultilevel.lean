import ResidualProcesses.MLREMLGeneralBLUP

/-! # General multi-level ML/REML: the multi-level model as a linear covariance family

The model `(M1)–(M2)` with levels `l ∈ Lv`, `m_{n,l}` groups at level `l`, `k_l = |Q l|`
random-effect coefficients per group, level designs
`Z_{n,l} ∈ ℝ^{n × (Q_l × [m_{n,l}])}` (columns arranged by group), and the covariance blocks
`D_l(θ) = Σ_k θ_k E_{l,k}`, where `θ ∈ ℝ^K` collects the free entries of `D_1, …, D_L` (for the
paper's parametrisation the `E_{l,k}` are the symmetric elementary matrices of the free
entries; any fixed symmetric `E_{l,k}` are allowed).  The random-effect columns of all
levels are enumerated by an equivalence `col : Fin J ≃ Σ_l Q_l × [m_{n,l}]`, the
concatenated design is `Z_n = [Z_{n,1}, …, Z_{n,L}]` (`concat`) and the random-effect
covariance is `Λ(θ) = blockdiag_l(I_{m_l} ⊗ D_l(θ))` (`blockCov`).

* `MultilevelDesign`: the design data; `D.G m`, `D.L m k`, `D.LS S m k`, `D.Dθ l θ`.
* `relCov_eq`: `V(θ) = relativeCovariance (D.G m) (lam (D.L m) θ) = I + Σ_l Z_l (I ⊗ D_l(θ)) Z_lᵀ`
  (the paper's (eq:Vn)) and `contribution_LS_eq`: `C_S(θ) = Σ_{l∈S} Z_l (I ⊗ D_l(θ)) Z_lᵀ`.
* `family_conditions`: the hypotheses of the linear-family theorems hold with
  `b = z² Σ_{l,k} ‖E_{l,k}‖` whenever `sup_n max_l ‖Z_{n,l}‖_op ≤ z`; `Λ(θ) ⪰ 0` whenever
  every `D_l(θ) ⪰ 0`.
-/

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ResidualProcesses
namespace MLREMLGeneralMultilevel

open MLREMLGeneralMatrix MLREMLGeneralFamily LMMOracle RootStability

/-! ### Block-diagonal algebra -/

section Blocks

theorem blockDiagonal'_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {m' : ι → Type*}
    [∀ i, Fintype (m' i)] (M : ∀ i, Matrix (m' i) (m' i) ℝ) (x : (Σ i, m' i) → ℝ) (l : ι)
    (a : m' l) :
    (Matrix.blockDiagonal' M *ᵥ x) ⟨l, a⟩ = (M l *ᵥ fun a' ↦ x ⟨l, a'⟩) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single l]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro l' _ hl'
    refine Finset.sum_eq_zero (fun a' _ ↦ ?_)
    rw [Matrix.blockDiagonal'_apply_ne M a a' (Ne.symm hl'), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ l) h

theorem blockDiagonal_mulVec_apply {q o : Type*} [Fintype q] [Fintype o] [DecidableEq o]
    (d : o → Matrix q q ℝ) (x : q × o → ℝ) (a : q) (g : o) :
    (Matrix.blockDiagonal d *ᵥ x) (a, g) = (d g *ᵥ fun a' ↦ x (a', g)) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single g]
  · simp only [Matrix.blockDiagonal_apply_eq]
  · intro g' _ hg'
    refine Finset.sum_eq_zero (fun a' _ ↦ ?_)
    rw [Matrix.blockDiagonal_apply_ne d a a' (Ne.symm hg'), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ g) h

variable {Lv : Type*} [Fintype Lv] [DecidableEq Lv] {Q : Lv → Type*} [∀ l, Fintype (Q l)]
  [∀ l, DecidableEq (Q l)]

/-- The random-effect covariance `blockdiag_l(I_{m_l} ⊗ B_l)`, re-indexed by `col`. -/
noncomputable def blockCov {J : ℕ} (mg : Lv → ℕ) (col : Fin J ≃ Σ l, Q l × Fin (mg l))
    (B : (l : Lv) → Matrix (Q l) (Q l) ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  (Matrix.blockDiagonal' (fun l ↦ Matrix.blockDiagonal (fun _ : Fin (mg l) ↦ B l))).submatrix
    col col

/-- The concatenated random-effect design `[Z_1, …, Z_L]`, columns enumerated by `col`. -/
noncomputable def concat {n J : ℕ} (mg : Lv → ℕ) (col : Fin J ≃ Σ l, Q l × Fin (mg l))
    (Z : (l : Lv) → Matrix (Fin n) (Q l × Fin (mg l)) ℝ) : Matrix (Fin n) (Fin J) ℝ :=
  Matrix.of fun i j ↦ Z (col j).1 i (col j).2

theorem blockCov_add {J : ℕ} (mg : Lv → ℕ) (col : Fin J ≃ Σ l, Q l × Fin (mg l))
    (B B' : (l : Lv) → Matrix (Q l) (Q l) ℝ) :
    blockCov mg col (B + B') = blockCov mg col B + blockCov mg col B' := by
  ext i j
  simp only [blockCov, Matrix.submatrix_apply, Matrix.add_apply, Matrix.blockDiagonal'_apply,
    Matrix.blockDiagonal_apply, Pi.add_apply]
  split_ifs <;> simp

theorem blockCov_smul {J : ℕ} (mg : Lv → ℕ) (col : Fin J ≃ Σ l, Q l × Fin (mg l)) (c : ℝ)
    (B : (l : Lv) → Matrix (Q l) (Q l) ℝ) :
    blockCov mg col (c • B) = c • blockCov mg col B := by
  ext i j
  simp only [blockCov, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.blockDiagonal'_apply,
    Matrix.blockDiagonal_apply, Pi.smul_apply]
  split_ifs <;> simp

/-- `blockCov` as a linear map in the blocks. -/
noncomputable def blockCovL {J : ℕ} (mg : Lv → ℕ) (col : Fin J ≃ Σ l, Q l × Fin (mg l)) :
    ((l : Lv) → Matrix (Q l) (Q l) ℝ) →ₗ[ℝ] Matrix (Fin J) (Fin J) ℝ where
  toFun := blockCov mg col
  map_add' := blockCov_add mg col
  map_smul' := blockCov_smul mg col

theorem blockCov_transpose {J : ℕ} (mg : Lv → ℕ) (col : Fin J ≃ Σ l, Q l × Fin (mg l))
    (B : (l : Lv) → Matrix (Q l) (Q l) ℝ) (hB : ∀ l, (B l)ᵀ = B l) :
    (blockCov mg col B)ᵀ = blockCov mg col B := by
  unfold blockCov
  rw [Matrix.transpose_submatrix, Matrix.blockDiagonal'_transpose]
  congr 2
  funext l
  rw [Matrix.blockDiagonal_transpose]
  congr 1
  funext _
  exact hB l

/-- **Quadratic (bilinear) form of the block covariance**: a sum over levels and groups of
the forms of the blocks. -/
theorem blockCov_bilinear {J : ℕ} (mg : Lv → ℕ) (col : Fin J ≃ Σ l, Q l × Fin (mg l))
    (B : (l : Lv) → Matrix (Q l) (Q l) ℝ) (y y' : Fin J → ℝ) :
    y ⬝ᵥ (blockCov mg col B *ᵥ y') =
      ∑ l, ∑ g : Fin (mg l), (fun a ↦ y (col.symm ⟨l, (a, g)⟩)) ⬝ᵥ
        (B l *ᵥ fun a ↦ y' (col.symm ⟨l, (a, g)⟩)) := by
  unfold blockCov
  rw [Matrix.submatrix_mulVec_equiv, ← comp_equiv_symm_dotProduct]
  simp only [dotProduct, Fintype.sum_sigma, Function.comp_apply]
  refine Finset.sum_congr rfl (fun l _ ↦ ?_)
  simp only [blockDiagonal'_mulVec_apply, Fintype.sum_prod_type, blockDiagonal_mulVec_apply]
  rw [Finset.sum_comm]
  rfl

theorem concat_transpose_mulVec {n J : ℕ} (mg : Lv → ℕ) (col : Fin J ≃ Σ l, Q l × Fin (mg l))
    (Z : (l : Lv) → Matrix (Fin n) (Q l × Fin (mg l)) ℝ) (x : Fin n → ℝ) (l : Lv)
    (a : Q l × Fin (mg l)) :
    ((concat mg col Z)ᵀ *ᵥ x) (col.symm ⟨l, a⟩) = ((Z l)ᵀ *ᵥ x) a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, concat, Matrix.of_apply]
  rw [Equiv.apply_symm_apply]

/-- The quadratic form of `Z Λ Zᵀ` as a sum over levels and groups. -/
theorem concat_quad {n J : ℕ} (mg : Lv → ℕ) (col : Fin J ≃ Σ l, Q l × Fin (mg l))
    (Z : (l : Lv) → Matrix (Fin n) (Q l × Fin (mg l)) ℝ) (B : (l : Lv) → Matrix (Q l) (Q l) ℝ)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (contribution (concat mg col Z) (blockCov mg col B) *ᵥ x) =
      ∑ l, ∑ g : Fin (mg l), (fun a ↦ ((Z l)ᵀ *ᵥ x) (a, g)) ⬝ᵥ
        (B l *ᵥ fun a ↦ ((Z l)ᵀ *ᵥ x) (a, g)) := by
  rw [contribution, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_transpose,
    blockCov_bilinear]
  simp only [concat_transpose_mulVec]

end Blocks

/-! ### The multi-level design -/

section Design

variable {N : ℕ → ℕ} {Lv : Type*} [Fintype Lv] [DecidableEq Lv] {Q : Lv → Type*}
  [∀ l, Fintype (Q l)] [∀ l, DecidableEq (Q l)] {K : ℕ}

/-- **A multi-level design** (conditions (M1)–(M2)): group counts `m_{n,l}`, the enumeration
`col` of the random-effect columns, the level designs `Z_{n,l}` and the linear
parametrisation `D_l(θ) = Σ_k θ_k E_{l,k}` (symmetric `E_{l,k}`) of the covariance blocks. -/
structure MultilevelDesign (N : ℕ → ℕ) (Lv : Type*) [Fintype Lv] [DecidableEq Lv]
    (Q : Lv → Type*) [∀ l, Fintype (Q l)] [∀ l, DecidableEq (Q l)] (K : ℕ) where
  /-- the number of groups at each level -/
  mg : ℕ → Lv → ℕ
  /-- the number of random-effect columns -/
  J : ℕ → ℕ
  /-- the enumeration of the random-effect columns by `(level, (coefficient, group))` -/
  col : (m : ℕ) → Fin (J m) ≃ Σ l, Q l × Fin (mg m l)
  /-- the level designs `Z_{n,l}` -/
  Z : (m : ℕ) → (l : Lv) → Matrix (Fin (N m)) (Q l × Fin (mg m l)) ℝ
  /-- the directions of the parametrisation of `D_l` -/
  E : (l : Lv) → Fin K → Matrix (Q l) (Q l) ℝ
  E_symm : ∀ l k, (E l k)ᵀ = E l k

namespace MultilevelDesign

variable (D : MultilevelDesign N Lv Q K)

/-- `D_l(θ) = Σ_k θ_k E_{l,k}`. -/
noncomputable def Dθ (l : Lv) (θ : Fin K → ℝ) : Matrix (Q l) (Q l) ℝ := ∑ k, θ k • D.E l k

/-- The concatenated design `Z_n`. -/
noncomputable def G (m : ℕ) : Matrix (Fin (N m)) (Fin (D.J m)) ℝ :=
  concat (D.mg m) (D.col m) (D.Z m)

/-- The direction `∂_k Λ(θ) = blockdiag_l(I ⊗ E_{l,k})`. -/
noncomputable def L (m : ℕ) (k : Fin K) : Matrix (Fin (D.J m)) (Fin (D.J m)) ℝ :=
  blockCov (D.mg m) (D.col m) (fun l ↦ D.E l k)

/-- The direction `∂_k Λ_S(θ) = blockdiag_l(1{l ∈ S} I ⊗ E_{l,k})`. -/
noncomputable def LS (S : Finset Lv) (m : ℕ) (k : Fin K) : Matrix (Fin (D.J m)) (Fin (D.J m)) ℝ :=
  blockCov (D.mg m) (D.col m) (fun l ↦ if l ∈ S then D.E l k else 0)

/-- The constant `Σ_{l,k} ‖E_{l,k}‖` of the parametrisation. -/
noncomputable def ebound : ℝ := ∑ l, ∑ k, ‖D.E l k‖

theorem ebound_nonneg : 0 ≤ D.ebound :=
  Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _))

theorem Dθ_transpose (l : Lv) (θ : Fin K → ℝ) : (D.Dθ l θ)ᵀ = D.Dθ l θ := by
  simp only [Dθ, Matrix.transpose_sum, Matrix.transpose_smul, D.E_symm]

theorem lam_L (m : ℕ) (θ : Fin K → ℝ) :
    lam (D.L m) θ = blockCov (D.mg m) (D.col m) (fun l ↦ D.Dθ l θ) := by
  have h : (fun l ↦ D.Dθ l θ) = ∑ k, θ k • (fun l ↦ D.E l k) := by
    funext l
    simp only [Dθ, Finset.sum_apply, Pi.smul_apply]
  rw [h]
  have := map_sum (blockCovL (D.mg m) (D.col m)) (fun k ↦ θ k • (fun l ↦ D.E l k)) Finset.univ
  simp only [map_smul] at this
  exact this.symm

theorem lam_LS (S : Finset Lv) (m : ℕ) (θ : Fin K → ℝ) :
    lam (D.LS S m) θ =
      blockCov (D.mg m) (D.col m) (fun l ↦ if l ∈ S then D.Dθ l θ else 0) := by
  have h : (fun l ↦ if l ∈ S then D.Dθ l θ else 0) =
      ∑ k, θ k • (fun l ↦ if l ∈ S then D.E l k else 0) := by
    funext l
    simp only [Dθ, Finset.sum_apply, Pi.smul_apply]
    split_ifs
    · rfl
    · simp
  rw [h]
  have := map_sum (blockCovL (D.mg m) (D.col m))
    (fun k ↦ θ k • (fun l ↦ if l ∈ S then D.E l k else 0)) Finset.univ
  simp only [map_smul] at this
  exact this.symm

theorem L_transpose (m : ℕ) (k : Fin K) : (D.L m k)ᵀ = D.L m k :=
  blockCov_transpose _ _ _ (fun l ↦ D.E_symm l k)

theorem LS_transpose (S : Finset Lv) (m : ℕ) (k : Fin K) : (D.LS S m k)ᵀ = D.LS S m k := by
  refine blockCov_transpose _ _ _ (fun l ↦ ?_)
  split_ifs
  · exact D.E_symm l k
  · exact Matrix.transpose_zero

/-- The operator-norm bound of a level-design quadratic form. -/
theorem contribution_blockCov_norm (m : ℕ) (z : ℝ) (hZ : ∀ l, ‖D.Z m l‖ ≤ z)
    (B : (l : Lv) → Matrix (Q l) (Q l) ℝ) (hB : ∀ l, (B l)ᵀ = B l) :
    ‖contribution (D.G m) (blockCov (D.mg m) (D.col m) B)‖ ≤ z ^ 2 * ∑ l, ‖B l‖ := by
  apply norm_le_of_quad_transpose (contribution_transpose _ (blockCov_transpose _ _ _ hB))
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)))
  intro x
  rw [G, concat_quad]
  have hlev : ∀ l, |∑ g : Fin (D.mg m l), (fun a ↦ ((D.Z m l)ᵀ *ᵥ x) (a, g)) ⬝ᵥ
      (B l *ᵥ fun a ↦ ((D.Z m l)ᵀ *ᵥ x) (a, g))| ≤ ‖B l‖ * (z ^ 2 * (x ⬝ᵥ x)) := by
    intro l
    have hsum : ∑ g : Fin (D.mg m l), (fun a ↦ ((D.Z m l)ᵀ *ᵥ x) (a, g)) ⬝ᵥ
        (fun a ↦ ((D.Z m l)ᵀ *ᵥ x) (a, g)) = ((D.Z m l)ᵀ *ᵥ x) ⬝ᵥ ((D.Z m l)ᵀ *ᵥ x) := by
      simp only [dotProduct, Fintype.sum_prod_type]
      exact Finset.sum_comm
    have hZx : ((D.Z m l)ᵀ *ᵥ x) ⬝ᵥ ((D.Z m l)ᵀ *ᵥ x) ≤ z ^ 2 * (x ⬝ᵥ x) := by
      have h := sum_sq_mulVec_le_of_norm_le (D.Z m l)ᵀ (c := z)
        (by rw [opNorm_transpose]; exact hZ l) x
      simpa only [dotProduct, sq] using h
    calc |∑ g : Fin (D.mg m l), (fun a ↦ ((D.Z m l)ᵀ *ᵥ x) (a, g)) ⬝ᵥ
          (B l *ᵥ fun a ↦ ((D.Z m l)ᵀ *ᵥ x) (a, g))|
        ≤ ∑ g : Fin (D.mg m l), ‖B l‖ * ((fun a ↦ ((D.Z m l)ᵀ *ᵥ x) (a, g)) ⬝ᵥ
          (fun a ↦ ((D.Z m l)ᵀ *ᵥ x) (a, g))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun g _ ↦ quad_le_opNorm _ _))
      _ = ‖B l‖ * (((D.Z m l)ᵀ *ᵥ x) ⬝ᵥ ((D.Z m l)ᵀ *ᵥ x)) := by rw [← Finset.mul_sum, hsum]
      _ ≤ ‖B l‖ * (z ^ 2 * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hZx (norm_nonneg _)
  calc |∑ l, ∑ g : Fin (D.mg m l), (fun a ↦ ((D.Z m l)ᵀ *ᵥ x) (a, g)) ⬝ᵥ
        (B l *ᵥ fun a ↦ ((D.Z m l)ᵀ *ᵥ x) (a, g))|
      ≤ ∑ l, ‖B l‖ * (z ^ 2 * (x ⬝ᵥ x)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l _ ↦ hlev l))
    _ = z ^ 2 * (∑ l, ‖B l‖) * (x ⬝ᵥ x) := by rw [← Finset.sum_mul]; ring

theorem L_norm (m : ℕ) (z : ℝ) (hZ : ∀ l, ‖D.Z m l‖ ≤ z) (k : Fin K) :
    ‖contribution (D.G m) (D.L m k)‖ ≤ z ^ 2 * D.ebound := by
  refine (D.contribution_blockCov_norm m z hZ _ (fun l ↦ D.E_symm l k)).trans ?_
  gcongr
  exact Finset.sum_le_sum (fun l _ ↦ Finset.single_le_sum (f := fun k ↦ ‖D.E l k‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k))

theorem LS_norm (S : Finset Lv) (m : ℕ) (z : ℝ) (hZ : ∀ l, ‖D.Z m l‖ ≤ z) (k : Fin K) :
    ‖contribution (D.G m) (D.LS S m k)‖ ≤ z ^ 2 * D.ebound := by
  refine (D.contribution_blockCov_norm m z hZ _ (fun l ↦ ?_)).trans ?_
  · split_ifs
    · exact D.E_symm l k
    · exact Matrix.transpose_zero
  · gcongr
    refine Finset.sum_le_sum (fun l _ ↦ ?_)
    split_ifs
    · exact Finset.single_le_sum (f := fun k ↦ ‖D.E l k‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ k)
    · rw [norm_zero]
      exact Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)

/-- `Λ(θ) ⪰ 0` whenever every `D_l(θ) ⪰ 0` (i.e. `θ ∈ Θ₊`). -/
theorem lam_posSemidef (m : ℕ) (θ : Fin K → ℝ) (hθ : ∀ l, (D.Dθ l θ).PosSemidef) :
    (lam (D.L m) θ).PosSemidef := by
  rw [D.lam_L, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_transpose (blockCov_transpose _ _ _ (fun l ↦ D.Dθ_transpose l θ)),
    fun y ↦ ?_⟩
  rw [star_trivial, blockCov_bilinear]
  refine Finset.sum_nonneg (fun l _ ↦ Finset.sum_nonneg (fun g _ ↦ ?_))
  have := (hθ l).dotProduct_mulVec_nonneg (fun a ↦ y ((D.col m).symm ⟨l, (a, g)⟩))
  rwa [star_trivial] at this

/-- **The relative covariance is the paper's `V_n(θ) = I + Σ_l Z_l (I ⊗ D_l(θ)) Z_lᵀ`**
(eq:Vn), with `I ⊗ D_l` written as the block-diagonal matrix with blocks `D_l` indexed by the
groups. -/
theorem relCov_eq (m : ℕ) (θ : Fin K → ℝ) :
    relativeCovariance (D.G m) (lam (D.L m) θ) =
      1 + ∑ l, D.Z m l * Matrix.blockDiagonal (fun _ : Fin (D.mg m l) ↦ D.Dθ l θ) *
        (D.Z m l)ᵀ := by
  rw [relativeCovariance, D.lam_L]
  congr 1
  ext i i'
  have h := concat_quad (D.mg m) (D.col m) (D.Z m) (fun l ↦ D.Dθ l θ)
  -- bilinear identity through the polarisation of the two forms
  have hbil : ∀ x x' : Fin (N m) → ℝ,
      x ⬝ᵥ (contribution (D.G m) (blockCov (D.mg m) (D.col m) (fun l ↦ D.Dθ l θ)) *ᵥ x') =
        x ⬝ᵥ ((∑ l, D.Z m l * Matrix.blockDiagonal (fun _ : Fin (D.mg m l) ↦ D.Dθ l θ) *
          (D.Z m l)ᵀ) *ᵥ x') := by
    intro x x'
    rw [G, contribution, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_transpose,
      blockCov_bilinear, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl (fun l _ ↦ ?_)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_transpose]
    simp only [concat_transpose_mulVec]
    simp only [dotProduct, Fintype.sum_prod_type, blockDiagonal_mulVec_apply]
    exact Finset.sum_comm
  have := hbil (Pi.single i 1) (Pi.single i' 1)
  simpa using this

/-- **`C_S(θ) = Σ_{l ∈ S} Z_l (I ⊗ D_l(θ)) Z_lᵀ`**, the covariance contribution of the levels
in `S`, so that `predictor (D.G m) (lam (D.L m) θ) (lam (D.LS S m) θ) = C_S(θ) V(θ)⁻¹ = H_S(θ)`. -/
theorem contribution_LS_eq (S : Finset Lv) (m : ℕ) (θ : Fin K → ℝ) :
    contribution (D.G m) (lam (D.LS S m) θ) =
      ∑ l ∈ S, D.Z m l * Matrix.blockDiagonal (fun _ : Fin (D.mg m l) ↦ D.Dθ l θ) *
        (D.Z m l)ᵀ := by
  rw [D.lam_LS]
  ext i i'
  have hbil : ∀ x x' : Fin (N m) → ℝ,
      x ⬝ᵥ (contribution (D.G m) (blockCov (D.mg m) (D.col m)
        (fun l ↦ if l ∈ S then D.Dθ l θ else 0)) *ᵥ x') =
        x ⬝ᵥ ((∑ l ∈ S, D.Z m l * Matrix.blockDiagonal (fun _ : Fin (D.mg m l) ↦ D.Dθ l θ) *
          (D.Z m l)ᵀ) *ᵥ x') := by
    intro x x'
    rw [G, contribution, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_transpose,
      blockCov_bilinear, Matrix.sum_mulVec, dotProduct_sum, ← Finset.sum_filter_add_sum_filter_not
        Finset.univ (fun l ↦ l ∈ S)]
    have h0 : ∑ l ∈ Finset.univ.filter (fun l ↦ ¬ l ∈ S), ∑ g : Fin (D.mg m l),
        (fun a ↦ ((D.G m)ᵀ *ᵥ x) ((D.col m).symm ⟨l, (a, g)⟩)) ⬝ᵥ
          ((if l ∈ S then D.Dθ l θ else 0) *ᵥ
            fun a ↦ ((D.G m)ᵀ *ᵥ x') ((D.col m).symm ⟨l, (a, g)⟩)) = 0 := by
      refine Finset.sum_eq_zero (fun l hl ↦ Finset.sum_eq_zero (fun g _ ↦ ?_))
      rw [Finset.mem_filter] at hl
      simp only [hl.2, ↓reduceIte, Matrix.zero_mulVec, dotProduct_zero]
    rw [show (D.G m) = concat (D.mg m) (D.col m) (D.Z m) from rfl] at h0
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl (fun l hl ↦ ?_)
    simp only [hl, ↓reduceIte]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_transpose]
    simp only [concat_transpose_mulVec]
    simp only [dotProduct, Fintype.sum_prod_type, blockDiagonal_mulVec_apply]
    exact Finset.sum_comm
  have := hbil (Pi.single i 1) (Pi.single i' 1)
  simpa using this

/-- **The multi-level model satisfies the hypotheses of the linear-family theorems** with
`b = z² Σ_{l,k} ‖E_{l,k}‖`, for every set of levels `S`, whenever
`sup_n max_l ‖Z_{n,l}‖_op ≤ z`, and `Λ(θ') ⪰ 0` for every `θ' ∈ Θ₊`. -/
theorem family_conditions (S : Finset Lv) (z : ℝ) (hZ : ∀ m l, ‖D.Z m l‖ ≤ z) :
    (∀ m k, (D.L m k)ᵀ = D.L m k) ∧ (∀ m k, (D.LS S m k)ᵀ = D.LS S m k) ∧
    0 ≤ z ^ 2 * D.ebound ∧
    (∀ m k, ‖contribution (D.G m) (D.L m k)‖ ≤ z ^ 2 * D.ebound) ∧
    (∀ m k, ‖contribution (D.G m) (D.LS S m k)‖ ≤ z ^ 2 * D.ebound) ∧
    (∀ m (θ' : Fin K → ℝ), (∀ l, (D.Dθ l θ').PosSemidef) → (lam (D.L m) θ').PosSemidef) :=
  ⟨D.L_transpose, D.LS_transpose S, mul_nonneg (sq_nonneg _) D.ebound_nonneg,
    fun m k ↦ D.L_norm m z (hZ m) k, fun m k ↦ D.LS_norm S m z (hZ m) k,
    fun m θ' h ↦ D.lam_posSemidef m θ' h⟩

end MultilevelDesign

end Design

end MLREMLGeneralMultilevel
end ResidualProcesses
