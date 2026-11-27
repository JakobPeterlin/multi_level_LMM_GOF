import ResidualProcesses.GraphStability

/-! Connected bipartite cell support and coercivity of centered additive designs. -/

open Matrix Finset Filter Topology
open scoped BigOperators Real

namespace ResidualProcesses
namespace ConnectedDesign

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def cellAdj (P : Matrix ι κ ℝ) : ι ⊕ κ → ι ⊕ κ → Prop
  | .inl i, .inr j => 0 < P i j
  | .inr j, .inl i => 0 < P i j
  | _, _ => False

def Connected (P : Matrix ι κ ℝ) : Prop :=
  ∀ v w, Relation.EqvGen (cellAdj P) v w

/-- A function constant across every observed edge is constant on a connected
cell graph. The connectivity premise is finite path connectivity. -/
theorem edge_constant (P : Matrix ι κ ℝ) (hP : Connected P) (f : ι ⊕ κ → ℝ)
    (hf : ∀ i j, 0 < P i j → f (.inl i)=f (.inr j)) (v w : ι ⊕ κ) : f v=f w := by
  have h := hP v w
  induction h with
  | rel v w h =>
      cases v <;> cases w <;> simp only [cellAdj] at h
      · exact hf _ _ h
      · exact (hf _ _ h).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Connected observed support identifies all centered additive coefficients,
including the common intercept. -/
theorem connected_additive_kernel (P : Matrix ι κ ℝ) (hP : Connected P)
    (hm : 0 < Fintype.card ι) (hk : 0 < Fintype.card κ)
    (a₀ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (ha : ∑ i, a i=0) (hb : ∑ j, b j=0)
    (hedge : ∀ i j, 0 < P i j → a₀+a i+b j=0) :
    a₀=0 ∧ a=0 ∧ b=0 := by
  classical
  letI : Nonempty ι := Fintype.card_pos_iff.mp hm
  letI : Nonempty κ := Fintype.card_pos_iff.mp hk
  let i₀ : ι := Classical.choice inferInstance
  let j₀ : κ := Classical.choice inferInstance
  let f : ι ⊕ κ → ℝ := Sum.elim a (fun j ↦ -a₀-b j)
  have hf i j (h : 0 < P i j) : f (.inl i)=f (.inr j) := by
    dsimp [f]
    linarith [hedge i j h]
  have hai i : a i=a i₀ := edge_constant P hP f hf (.inl i) (.inl i₀)
  have haz : a i₀=0 := by
    have hsum : (∑ i, a i)=(Fintype.card ι : ℝ)*a i₀ := by simp_rw [hai]; simp
    have hmR : (0 : ℝ)<Fintype.card ι := by exact_mod_cast hm
    nlinarith
  have hbj j : b j = -a₀ := by
    have h := edge_constant P hP f hf (.inl i₀) (.inr j)
    change a i₀ = -a₀-b j at h
    linarith
  have hzero : a₀=0 := by
    have hsum : (∑ j, b j)=(Fintype.card κ : ℝ)*(-a₀) := by simp_rw [hbj]; simp
    have hkR : (0 : ℝ)<Fintype.card κ := by exact_mod_cast hk
    nlinarith
  exact ⟨hzero,funext (fun i ↦ (hai i).trans haz),funext (fun j ↦ by simpa [hzero] using hbj j)⟩

noncomputable def centeredSpace : Submodule ℝ (EuclideanSpace ℝ (Option (ι ⊕ κ))) where
  carrier := {x | (∑ i, x (some (.inl i)))=0 ∧ (∑ j, x (some (.inr j)))=0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    constructor <;> simp only [PiLp.add_apply,Finset.sum_add_distrib,hx.1,hx.2,hy.1,hy.2,add_zero]
  smul_mem' := by
    intro c x hx
    constructor <;> simp only [PiLp.smul_apply,smul_eq_mul,← Finset.mul_sum,hx.1,hx.2,mul_zero]

noncomputable def designMap (P : Matrix ι κ ℝ) :
    EuclideanSpace ℝ (Option (ι ⊕ κ)) →ₗ[ℝ] EuclideanSpace ℝ (ι × κ) where
  toFun x := WithLp.toLp 2 (fun ij ↦ Real.sqrt (P ij.1 ij.2)*
    (x none+x (some (.inl ij.1))+x (some (.inr ij.2))))
  map_add' := by
    intro x y
    apply PiLp.ext
    intro ij
    change Real.sqrt (P ij.1 ij.2)*((x none+y none)+(x (some (.inl ij.1))+y (some (.inl ij.1)))+
      (x (some (.inr ij.2))+y (some (.inr ij.2))))=_
    simp only [PiLp.add_apply]
    ring
  map_smul' := by
    intro c x
    apply PiLp.ext
    intro ij
    change Real.sqrt (P ij.1 ij.2)*(c*x none+c*x (some (.inl ij.1))+c*x (some (.inr ij.2)))=_
    simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

noncomputable def centeredMap (P : Matrix ι κ ℝ) :=
  (designMap P).comp (centeredSpace (ι := ι) (κ := κ)).subtype

theorem centered_map_injective (P : Matrix ι κ ℝ) (hP : Connected P)
    (hm : 0 < Fintype.card ι) (hk : 0 < Fintype.card κ) :
    Function.Injective (centeredMap P) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hedge i j (hij : 0 < P i j) :
      x.val none+x.val (some (.inl i))+x.val (some (.inr j))=0 := by
    have h := congrArg (fun y : EuclideanSpace ℝ (ι × κ) ↦ y (i,j)) hx
    change Real.sqrt (P i j)*(x.val none+x.val (some (.inl i))+x.val (some (.inr j)))=0 at h
    exact (mul_eq_zero.mp h).resolve_left (Real.sqrt_pos.mpr hij).ne'
  have h := connected_additive_kernel P hP hm hk (x.val none)
    (fun i ↦ x.val (some (.inl i))) (fun j ↦ x.val (some (.inr j)))
    x.property.1 x.property.2 hedge
  apply Subtype.ext
  apply PiLp.ext
  intro i
  cases i with
  | none => exact h.1
  | some i =>
      cases i with
      | inl i => exact congrFun h.2.1 i
      | inr j => exact congrFun h.2.2 j

theorem design_norm_sq (P : Matrix ι κ ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (x : EuclideanSpace ℝ (Option (ι ⊕ κ))) :
    ‖designMap P x‖^2=∑ i, ∑ j, P i j*(x none+x (some (.inl i))+x (some (.inr j)))^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change (Real.sqrt (P i j)*_)^2=_
  rw [mul_pow,Real.sq_sqrt (hP i j)]

/-- Connectivity and positive edge weights yield a positive fixed-design
coercivity constant on the centered additive space. -/
theorem connected_coercivity (P : Matrix ι κ ℝ) (hP : Connected P)
    (hpositive : ∀ i j, 0 ≤ P i j)
    (hm : 0 < Fintype.card ι) (hk : 0 < Fintype.card κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : centeredSpace (ι := ι) (κ := κ),
      c*‖x.val‖^2 ≤ ∑ i, ∑ j, P i j*(x.val none+x.val (some (.inl i))+x.val (some (.inr j)))^2 := by
  obtain ⟨K,hK,hanti⟩ := (centeredMap P).injective_iff_antilipschitz.mp
    (centered_map_injective P hP hm hk)
  have hKR : (0 : ℝ)<K := hK
  refine ⟨((K : ℝ)^2)⁻¹,by positivity,?_⟩
  intro x
  have hb := ZeroHomClass.bound_of_antilipschitz (centeredMap P) hanti x
  have hs := sq_le_sq₀ (norm_nonneg x) (mul_nonneg (by positivity) (norm_nonneg (centeredMap P x))) |>.mpr hb
  have hnorm : ‖centeredMap P x‖^2=∑ i, ∑ j, P i j*(x.val none+x.val (some (.inl i))+x.val (some (.inr j)))^2 :=
    design_norm_sq P hpositive x.val
  rw [mul_pow,hnorm] at hs
  change ((K : ℝ)^2)⁻¹*‖x‖^2 ≤ _
  exact (inv_mul_le_iff₀ (sq_pos_of_pos hKR)).mpr hs

theorem marginal_energy_le_norm (r : ι → ℝ) (c : κ → ℝ)
    (hr : ∀ i, r i ≤ 1) (hc : ∀ j, c j ≤ 1)
    (x : EuclideanSpace ℝ (Option (ι ⊕ κ))) :
    (x none)^2+(∑ i, r i*(x (some (.inl i)))^2)+
      (∑ j, c j*(x (some (.inr j)))^2) ≤ ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_option,Fintype.sum_sum_type]
  have hrb : (∑ i, r i*(x (some (.inl i)))^2) ≤ ∑ i, (x (some (.inl i)))^2 := by
    apply sum_le_sum
    intro i _
    exact mul_le_of_le_one_left (sq_nonneg _) (hr i)
  have hcb : (∑ j, c j*(x (some (.inr j)))^2) ≤ ∑ j, (x (some (.inr j)))^2 := by
    apply sum_le_sum
    intro j _
    exact mul_le_of_le_one_left (sq_nonneg _) (hc j)
  linarith

theorem marginal_le_one (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i=1) :
    ∀ i, r i ≤ 1 := by
  intro i
  rw [← hs]
  exact Finset.single_le_sum (fun j _ ↦ hr j) (mem_univ i)

/-- A fixed connected graph with positive observed weights satisfies (DS).
The conclusion holds for every centered coefficient array, with one common
strictly positive constant. -/
theorem connected_stability (P : Matrix ι κ ℝ) (hP : Connected P)
    (hpositive : ∀ i j, 0 ≤ P i j)
    (r : ι → ℝ) (c : κ → ℝ)
    (hrow : ∀ i, ∑ j, P i j=r i) (hcol : ∀ j, ∑ i, P i j=c j)
    (hrmass : ∑ i, r i=1) (hcmass : ∑ j, c j=1)
    (hm : 0 < Fintype.card ι) (hk : 0 < Fintype.card κ) :
    ∃ k : ℝ, 0 < k ∧ ∀ (a₀ : ℝ) (a : ι → ℝ) (b : κ → ℝ),
      (∑ i, a i)=0 → (∑ j, b j)=0 →
      k*(a₀^2+(∑ i, r i*(a i)^2)+(∑ j, c j*(b j)^2)) ≤
        ∑ i, ∑ j, P i j*(a₀+a i+b j)^2 := by
  obtain ⟨k,hk0,hkbound⟩ := connected_coercivity P hP hpositive hm hk
  have hrle := marginal_le_one r (fun i ↦ by rw [← hrow i]; exact sum_nonneg (fun j _ ↦ hpositive i j)) hrmass
  have hcle := marginal_le_one c (fun j ↦ by rw [← hcol j]; exact sum_nonneg (fun i _ ↦ hpositive i j)) hcmass
  refine ⟨k,hk0,?_⟩
  intro a₀ a b ha hb
  let x : centeredSpace (ι := ι) (κ := κ) :=
    ⟨WithLp.toLp 2 (fun v ↦ match v with
      | none => a₀
      | some (.inl i) => a i
      | some (.inr j) => b j),by exact ⟨ha,hb⟩⟩
  have hn := mul_le_mul_of_nonneg_left (marginal_energy_le_norm r c hrle hcle x.val) hk0.le
  exact hn.trans (hkbound x)

/-- Coordinate convergence on a fixed finite cell set uniformly preserves
half of every limiting positive cell weight. -/
theorem eventually_half_weights (P : Matrix ι κ ℝ) (Q : ℕ → Matrix ι κ ℝ)
    (hQ : ∀ n i j, 0 ≤ Q n i j)
    (hlim : ∀ i j, Tendsto (fun n ↦ Q n i j) atTop (𝓝 (P i j))) :
    ∀ᶠ n in atTop, ∀ i j, P i j/2 ≤ Q n i j := by
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases hp : 0 < P i j
  · have hh := (hlim i j).eventually (lt_mem_nhds (show P i j/2 < P i j by linarith))
    exact hh.mono (fun n hn ↦ hn.le)
  · exact Eventually.of_forall (fun n ↦ (show P i j/2 ≤ 0 by linarith [not_lt.mp hp]).trans (hQ n i j))

set_option maxHeartbeats 800000 in
/-- With fixed group counts and a connected limiting positive-weight graph,
the same strictly positive (DS) constant works eventually. Connectivity of
every finite graph alone is deliberately not substituted for this premise. -/
theorem uniform_connected_stability (P : Matrix ι κ ℝ) (Q : ℕ → Matrix ι κ ℝ)
    (hP : Connected P) (hpositive : ∀ i j, 0 ≤ P i j)
    (hQ : ∀ n i j, 0 ≤ Q n i j) (hmass : ∀ n, (∑ i, ∑ j, Q n i j)=1)
    (hlim : ∀ i j, Tendsto (fun n ↦ Q n i j) atTop (𝓝 (P i j)))
    (hm : 0 < Fintype.card ι) (hk : 0 < Fintype.card κ) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ n in atTop, ∀ (a₀ : ℝ) (a : ι → ℝ) (b : κ → ℝ),
      (∑ i, a i)=0 → (∑ j, b j)=0 →
      k*(a₀^2+(∑ i, (∑ j, Q n i j)*(a i)^2)+(∑ j, (∑ i, Q n i j)*(b j)^2)) ≤
        ∑ i, ∑ j, Q n i j*(a₀+a i+b j)^2 := by
  obtain ⟨k,hk0,hbound⟩ := connected_coercivity P hP hpositive hm hk
  refine ⟨k/2,by positivity,?_⟩
  filter_upwards [eventually_half_weights P Q hQ hlim] with n hn
  have hrle := marginal_le_one (fun i ↦ ∑ j, Q n i j)
    (fun i ↦ sum_nonneg (fun j _ ↦ hQ n i j)) (hmass n)
  have hcmass : (∑ j, ∑ i, Q n i j)=1 := by rw [Finset.sum_comm]; exact hmass n
  have hcle := marginal_le_one (fun j ↦ ∑ i, Q n i j)
    (fun j ↦ sum_nonneg (fun i _ ↦ hQ n i j)) hcmass
  intro a₀ a b ha hb
  let x : centeredSpace (ι := ι) (κ := κ) :=
    ⟨WithLp.toLp 2 (fun v ↦ match v with
      | none => a₀
      | some (.inl i) => a i
      | some (.inr j) => b j),by exact ⟨ha,hb⟩⟩
  have hden := marginal_energy_le_norm (fun i ↦ ∑ j, Q n i j)
    (fun j ↦ ∑ i, Q n i j) hrle hcle x.val
  have he : (∑ i, ∑ j, P i j*(a₀+a i+b j)^2)/2 ≤
      ∑ i, ∑ j, Q n i j*(a₀+a i+b j)^2 := by
    rw [Finset.sum_div]
    apply sum_le_sum
    intro i _
    rw [Finset.sum_div]
    apply sum_le_sum
    intro j _
    have hh := mul_le_mul_of_nonneg_right (hn i j) (sq_nonneg (a₀+a i+b j))
    nlinarith
  have hb := div_le_div_of_nonneg_right (hbound x) (by norm_num : (0 : ℝ) ≤ 2)
  have hd := mul_le_mul_of_nonneg_left hden (show 0 ≤ k/2 by positivity)
  change k*‖x.val‖^2/2 ≤ _ at hb
  change _ ≤ ‖x.val‖^2 at hden
  calc
    _ ≤ (k/2)*‖x.val‖^2 := hd
    _ = k*‖x.val‖^2/2 := by ring
    _ ≤ (∑ i, ∑ j, P i j*(a₀+a i+b j)^2)/2 := hb
    _ ≤ _ := he

end ConnectedDesign
end ResidualProcesses
