import ResidualProcesses.REMLPrediction

/-! Weighted additive-design coercivity. This file proves the centering and
spectral-gap bounds used to separate fitted random-effect components. -/

open Matrix Finset
open scoped BigOperators Real

namespace ResidualProcesses
namespace GraphStability

open ComponentPrediction PredictionMatrices

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def mean (w a : ι → ℝ) : ℝ := ∑ i, w i*a i
noncomputable def variance (w a : ι → ℝ) : ℝ := ∑ i, w i*(a i-mean w a)^2

theorem centered_mean (w a : ι → ℝ) (hw : ∑ i, w i=1) :
    ∑ i, w i*(a i-mean w a)=0 := by
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw,one_mul,mean]
  ring

theorem variance_nonneg (w a : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ variance w a := sum_nonneg (fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))

theorem variance_decomposition (w a : ι → ℝ) (hw : ∑ i, w i=1) :
    ∑ i, w i*(a i)^2=variance w a+(mean w a)^2 := by
  have h := centered_mean w a hw
  have he i : w i*(a i)^2=w i*(a i-mean w a)^2+
      2*mean w a*(w i*(a i-mean w a))+(mean w a)^2*w i := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,h,hw]
  dsimp [variance]
  ring

/-- An unweighted centering constraint plus a lower marginal mass controls
the discrepancy between weighted and unweighted centering. -/
theorem marginal_center_bound (w a : ι → ℝ) (c : ℝ)
    (hc : 0 < c) (hm : 0 < Fintype.card ι)
    (ha : ∑ i, a i=0) (hw : ∀ i, c/(Fintype.card ι : ℝ) ≤ w i) :
    (mean w a)^2 ≤ variance w a/c := by
  have hmR : (0 : ℝ)<Fintype.card ι := by exact_mod_cast hm
  have hs : ∑ i, (a i-mean w a)=-(Fintype.card ι : ℝ)*mean w a := by
    simp only [Finset.sum_sub_distrib,ha,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  have hcs := square_sum_le (fun i ↦ a i-mean w a)
  rw [hs] at hcs
  have hv : (c/(Fintype.card ι : ℝ))*∑ i, (a i-mean w a)^2 ≤ variance w a := by
    rw [Finset.mul_sum]
    exact sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _))
  have hcs' : (Fintype.card ι : ℝ)*(mean w a)^2 ≤ ∑ i, (a i-mean w a)^2 := by
    nlinarith
  have hh := mul_le_mul_of_nonneg_left hcs' (div_pos hc hmR).le
  have he : (c/(Fintype.card ι : ℝ))*((Fintype.card ι : ℝ)*(mean w a)^2)=c*(mean w a)^2 := by field_simp
  rw [he] at hh
  exact (le_div_iff₀ hc).mpr (by nlinarith [hh.trans hv])

/-- The scalar estimate after spectral centering, including the explicit
constant used in (SG). -/
theorem spectral_gap_scalar (a₀ u v Va Vb cross c γ : ℝ)
    (hc : 0 < c) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hVa : 0 ≤ Va) (hVb : 0 ≤ Vb)
    (hu : u^2 ≤ Va/c) (hv : v^2 ≤ Vb/c)
    (hcross : |cross| ≤ (1-γ)*Real.sqrt Va*Real.sqrt Vb) :
    min (1/2) (γ/(1+5/c))*(a₀^2+Va+u^2+Vb+v^2) ≤
      (a₀+u+v)^2+Va+Vb+2*cross := by
  let M := a₀+u+v
  let K := min (1/2) (γ/(1+5/c))
  have hc' : 0 < 1+5/c := by positivity
  have hK : 0 < K := lt_min (by norm_num) (div_pos hγ hc')
  have hK1 : 2*K ≤ 1 := by dsimp [K]; linarith [min_le_left (1/2 : ℝ) (γ/(1+5/c))]
  have hK2 : K*(1+5/c) ≤ γ := (le_div_iff₀ hc').mp (min_le_right _ _)
  have hsVa := Real.sq_sqrt hVa
  have hsVb := Real.sq_sqrt hVb
  have hs : 2*Real.sqrt Va*Real.sqrt Vb ≤ Va+Vb := by
    nlinarith [sq_nonneg (Real.sqrt Va-Real.sqrt Vb)]
  have hg := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hγ1)
  have hbase : M^2+γ*(Va+Vb) ≤ M^2+Va+Vb+2*cross := by
    have hh := (neg_le_abs cross).trans hcross
    nlinarith
  have hden : a₀^2+Va+u^2+Vb+v^2 ≤ 2*M^2+(1+5/c)*(Va+Vb) := by
    have hsum : (u+v)^2 ≤ 2*(u^2+v^2) := by nlinarith [sq_nonneg (u-v)]
    have ha : a₀^2 ≤ 2*M^2+2*(u+v)^2 := by
      dsimp [M]
      nlinarith [sq_nonneg (a₀+2*(u+v))]
    have huv : u^2+v^2 ≤ (Va+Vb)/c := by rw [add_div]; exact add_le_add hu hv
    calc
      _ ≤ 2*M^2+5*(u^2+v^2)+Va+Vb := by linarith
      _ ≤ 2*M^2+5*((Va+Vb)/c)+Va+Vb := by linarith
      _ = _ := by ring
  have hscale := mul_le_mul_of_nonneg_left hden hK.le
  have hfirst := mul_le_mul_of_nonneg_right hK1 (sq_nonneg M)
  have hsecond := mul_le_mul_of_nonneg_right hK2 (add_nonneg hVa hVb)
  change K*_ ≤ _
  change _ ≤ M^2+Va+Vb+2*cross
  nlinarith

noncomputable def normalizedCentered (P : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    Matrix ι κ ℝ := fun i j ↦ P i j/(Real.sqrt (r i)*Real.sqrt (c j))-
      Real.sqrt (r i)*Real.sqrt (c j)

theorem normalized_bilinear (P : Matrix ι κ ℝ) (r f : ι → ℝ) (c g : κ → ℝ)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hf : ∑ i, r i*f i=0) (hg : ∑ j, c j*g j=0) :
    (fun i ↦ Real.sqrt (r i)*f i) ⬝ᵥ
      (normalizedCentered P r c *ᵥ (fun j ↦ Real.sqrt (c j)*g j))=
      ∑ i, ∑ j, P i j*f i*g j := by
  have he i j : (Real.sqrt (r i)*f i)*
      (normalizedCentered P r c i j*(Real.sqrt (c j)*g j))=
      P i j*f i*g j-(r i*f i)*(c j*g j) := by
    dsimp [normalizedCentered]
    have hr0 := (Real.sqrt_pos.mpr (hr i)).ne'
    have hc0 := (Real.sqrt_pos.mpr (hc j)).ne'
    calc
      _ = P i j*f i*g j-(Real.sqrt (r i))^2*(Real.sqrt (c j))^2*f i*g j := by
        field_simp
      _ = _ := by rw [Real.sq_sqrt (hr i).le,Real.sq_sqrt (hc j).le]; ring
  simp only [dotProduct,Matrix.mulVec]
  simp_rw [Finset.mul_sum,he,Finset.sum_sub_distrib,← Finset.mul_sum,hg,mul_zero]
  simp

theorem weighted_norm (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ‖(WithLp.toLp 2 (fun i ↦ Real.sqrt (w i)*f i) : EuclideanSpace ℝ ι)‖=
      Real.sqrt (∑ i, w i*(f i)^2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (hw i)]

/-- The matrix operator condition (SG) implies its weighted cross-term
bound. All square-root marginal factors are derived, not postulated. -/
theorem spectral_cross_bound (P : Matrix ι κ ℝ) (r f : ι → ℝ) (c g : κ → ℝ)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hf : ∑ i, r i*f i=0) (hg : ∑ j, c j*g j=0) (ρ : ℝ)
    (hop : ‖(Matrix.toEuclideanLin (normalizedCentered P r c)).toContinuousLinearMap‖ ≤ ρ) :
    |∑ i, ∑ j, P i j*f i*g j| ≤
      ρ*Real.sqrt (∑ i, r i*(f i)^2)*Real.sqrt (∑ j, c j*(g j)^2) := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ Real.sqrt (r i)*f i)
  let y : EuclideanSpace ℝ κ := WithLp.toLp 2 (fun j ↦ Real.sqrt (c j)*g j)
  let T := (Matrix.toEuclideanLin (normalizedCentered P r c)).toContinuousLinearMap
  have hnorm : ‖T y‖ ≤ ρ*‖y‖ := (T.le_opNorm y).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg y))
  have hb := (abs_real_inner_le_norm (T y) x).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg x))
  have he : inner ℝ (T y) x=∑ i, ∑ j, P i j*f i*g j := by
    change inner ℝ (WithLp.toLp 2 (normalizedCentered P r c *ᵥ y.ofLp)) x=_
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    exact normalized_bilinear P r f c g hr hc hf hg
  rw [he] at hb
  have hx : ‖x‖=Real.sqrt (∑ i, r i*(f i)^2) := weighted_norm r f (fun i ↦ (hr i).le)
  have hy : ‖y‖=Real.sqrt (∑ j, c j*(g j)^2) := weighted_norm c g (fun j ↦ (hc j).le)
  rw [hx,hy] at hb
  nlinarith

theorem additive_energy_decomposition (P : Matrix ι κ ℝ) (r a : ι → ℝ) (c b : κ → ℝ)
    (hrow : ∀ i, ∑ j, P i j=r i) (hcol : ∀ j, ∑ i, P i j=c j)
    (hr : ∑ i, r i=1) (hc : ∑ j, c j=1) (a₀ : ℝ) :
    (∑ i, ∑ j, P i j*(a₀+a i+b j)^2)=
      (a₀+mean r a+mean c b)^2+variance r a+variance c b+
      2*(∑ i, ∑ j, P i j*(a i-mean r a)*(b j-mean c b)) := by
  let f := fun i ↦ a i-mean r a
  let g := fun j ↦ b j-mean c b
  let M := a₀+mean r a+mean c b
  have hrowf (v : ι → ℝ) : (∑ i, ∑ j, P i j*v i)=∑ i, r i*v i := by
    simp_rw [← Finset.sum_mul,hrow]
  have hcolf (v : κ → ℝ) : (∑ i, ∑ j, P i j*v j)=∑ j, c j*v j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,hcol]
  have hmass : (∑ i, ∑ j, P i j)=1 := by simp_rw [hrow]; exact hr
  have hf : (∑ i, ∑ j, P i j*f i)=0 := by rw [hrowf]; exact centered_mean r a hr
  have hg : (∑ i, ∑ j, P i j*g j)=0 := by rw [hcolf]; exact centered_mean c b hc
  have hsfa : (∑ i, ∑ j, P i j*(f i)^2)=variance r a := hrowf (fun i ↦ (f i)^2)
  have hsgb : (∑ i, ∑ j, P i j*(g j)^2)=variance c b := hcolf (fun j ↦ (g j)^2)
  have he i j : P i j*(a₀+a i+b j)^2=M^2*P i j+P i j*(f i)^2+P i j*(g j)^2+
      2*M*(P i j*f i)+2*M*(P i j*g j)+2*(P i j*f i*g j) := by
    dsimp [M,f,g]
    ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [hmass,hf,hg,hsfa,hsgb]
  dsimp [M,f,g]
  ring

set_option maxHeartbeats 800000 in
/-- The complete two-way (SG) sufficient condition for (DS), with the
paper's explicit constant. Missing cells are allowed; positive marginal
masses and the operator gap are the only geometric restrictions. -/
theorem two_way_spectral_stability (P : Matrix ι κ ℝ) (r a : ι → ℝ) (c b : κ → ℝ)
    (hrow : ∀ i, ∑ j, P i j=r i) (hcol : ∀ j, ∑ i, P i j=c j)
    (hrmass : ∑ i, r i=1) (hcmass : ∑ j, c j=1)
    (ha : ∑ i, a i=0) (hb : ∑ j, b j=0)
    (hm : 0 < Fintype.card ι) (hk : 0 < Fintype.card κ)
    (α γ : ℝ) (hα : 0 < α) (hγ : 0 < γ)
    (hr : ∀ i, α/(Fintype.card ι : ℝ) ≤ r i)
    (hc : ∀ j, α/(Fintype.card κ : ℝ) ≤ c j)
    (hop : ‖(Matrix.toEuclideanLin (normalizedCentered P r c)).toContinuousLinearMap‖ ≤ 1-γ)
    (a₀ : ℝ) :
    min (1/2) (γ/(1+5/α))*(a₀^2+(∑ i, r i*(a i)^2)+(∑ j, c j*(b j)^2)) ≤
      ∑ i, ∑ j, P i j*(a₀+a i+b j)^2 := by
  have hmR : (0 : ℝ)<Fintype.card ι := by exact_mod_cast hm
  have hkR : (0 : ℝ)<Fintype.card κ := by exact_mod_cast hk
  have hrpos i : 0 < r i := (div_pos hα hmR).trans_le (hr i)
  have hcpos j : 0 < c j := (div_pos hα hkR).trans_le (hc j)
  have hnormnonneg : 0 ≤ ‖(Matrix.toEuclideanLin (normalizedCentered P r c)).toContinuousLinearMap‖ := norm_nonneg _
  have hγ1 : γ ≤ 1 := by linarith
  have hcross := spectral_cross_bound P r (fun i ↦ a i-mean r a)
    c (fun j ↦ b j-mean c b) hrpos hcpos (centered_mean r a hrmass)
    (centered_mean c b hcmass) (1-γ) hop
  have h := spectral_gap_scalar a₀ (mean r a) (mean c b) (variance r a) (variance c b)
    (∑ i, ∑ j, P i j*(a i-mean r a)*(b j-mean c b)) α γ hα hγ hγ1
    (variance_nonneg r a (fun i ↦ (hrpos i).le))
    (variance_nonneg c b (fun j ↦ (hcpos j).le))
    (marginal_center_bound r a α hα hm ha hr) (marginal_center_bound c b α hα hk hb hc) hcross
  rw [additive_energy_decomposition P r a c b hrow hcol hrmass hcmass a₀,
    variance_decomposition r a hrmass,variance_decomposition c b hcmass]
  convert h using 1 <;> ring

end GraphStability
end ResidualProcesses
