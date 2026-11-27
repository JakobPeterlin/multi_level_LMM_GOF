import ResidualProcesses.ConnectedDesign

/-! Actual centered coefficient errors and the two-coordinate component
recovery bound for equally replicated three-profile cells. -/

open Matrix Finset MeasureTheory Filter Topology
open scoped BigOperators

namespace ResidualProcesses
namespace ComponentRecovery

open ComponentPrediction

variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq L]

noncomputable def average {G : Type*} [Fintype G] (b : G → ℝ) : ℝ :=
  (∑ g, b g)/(Fintype.card G : ℝ)

theorem centered_sum {G : Type*} [Fintype G] (b : G → ℝ)
    (hm : 0 < Fintype.card G) : ∑ g, (b g-average b)=0 := by
  have hm0 : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,average]
  field_simp
  ring

theorem centered_error_sum {G : Type*} [Fintype G] (fit b : G → ℝ)
    (hm : 0 < Fintype.card G) (hfit : ∑ g, fit g=0) :
    ∑ g, (fit g-(b g-average b))=0 := by
  rw [Finset.sum_sub_distrib,hfit,centered_sum b hm,sub_self]

noncomputable def coefficient {m : L → ℕ} (g : (l : L) → C → Fin (m l))
    (S : Finset L) (β : ℝ) (b : (l : L) → Fin (m l) → ℝ) (c : C) : ℝ :=
  β+∑ l ∈ S, b l (g l c)

noncomputable def target {m : L → ℕ} (g : (l : L) → C → Fin (m l))
    (S : Finset L) (β : ℝ) (b : (l : L) → Fin (m l) → ℝ) (c : C) : ℝ :=
  (β+∑ l, average (b l))+∑ l ∈ S, (b l (g l c)-average (b l))

theorem target_eq {m : L → ℕ} (g : (l : L) → C → Fin (m l))
    (S : Finset L) (β : ℝ) (b : (l : L) → Fin (m l) → ℝ) (c : C) :
    target g S β b c=coefficient g S β b c+∑ l ∈ univ \ S, average (b l) :=
  centered_subset_target S β (fun l ↦ b l (g l c)) (fun l ↦ average (b l))

theorem full_target_eq {m : L → ℕ} (g : (l : L) → C → Fin (m l))
    (β : ℝ) (b : (l : L) → Fin (m l) → ℝ) :
    target g univ β b=coefficient g univ β b := by
  funext c
  simp [target_eq]

theorem error_eq {m : L → ℕ} (g : (l : L) → C → Fin (m l))
    (S : Finset L) (fitβ β : ℝ) (fit b : (l : L) → Fin (m l) → ℝ) (c : C) :
    coefficient g S fitβ fit c-target g S β b c=
      (fitβ-(β+∑ l, average (b l)))+
        ∑ l ∈ S, (fit l (g l c)-(b l (g l c)-average (b l))) := by
  simp only [coefficient,target,Finset.sum_sub_distrib]
  ring

/-- The exact scalar component bound with the correct finite-group target.
The only design premise is (DS); centering of errors is derived from the
actual group averages and the fitted group sum, not assumed separately. -/
theorem scalar_recovery_bound {m : L → ℕ} (hm : ∀ l, 0 < m l)
    (g : (l : L) → C → Fin (m l)) (p : C → ℝ)
    (hp : ∀ c, 0 ≤ p c) (hmass : ∑ c, p c=1) (κ : ℝ) (hκ : 0 < κ)
    (hDS : ∀ (a₀ : ℝ) (a : (l : L) → Fin (m l) → ℝ),
      (∀ l, ∑ j, a l j=0) →
      κ*(a₀^2+∑ l, energy p (fun c ↦ a l (g l c))) ≤
        energy p (fun c ↦ a₀+∑ l, a l (g l c)))
    (S : Finset L) (fitβ β : ℝ) (fit b : (l : L) → Fin (m l) → ℝ)
    (hfit : ∀ l, ∑ j, fit l j=0) :
    energy p (fun c ↦ coefficient g S fitβ fit c-target g S β b c) ≤
      (((Fintype.card L : ℝ)+1)/κ)*
        energy p (fun c ↦ coefficient g univ fitβ fit c-coefficient g univ β b c) := by
  let a₀ := fitβ-(β+∑ l, average (b l))
  let a := fun l j ↦ fit l j-(b l j-average (b l))
  have ha l : ∑ j, a l j=0 :=
    centered_error_sum (fit l) (b l) (by simpa using hm l) (hfit l)
  have h := stable_subset_bound p hp hmass S a₀ (fun l c ↦ a l (g l c)) κ hκ (hDS a₀ a ha)
  have hsub c : coefficient g S fitβ fit c-target g S β b c=a₀+∑ l ∈ S, a l (g l c) :=
    error_eq g S fitβ β fit b c
  have hfull c : coefficient g univ fitβ fit c-coefficient g univ β b c=
      a₀+∑ l, a l (g l c) := by
    rw [← full_target_eq g β b]
    simpa only [Finset.mem_univ,ite_true,Finset.sum_const_zero,Finset.sum_filter] using error_eq g univ fitβ β fit b c
  simpa only [hsub,hfull] using h

noncomputable def profileEnergy (p A B : C → ℝ) : ℝ :=
  energy p A+(2/3)*energy p B

theorem profile_energy_nonneg (p A B : C → ℝ) (hp : ∀ c, 0 ≤ p c) :
    0 ≤ profileEnergy p A B := by
  exact add_nonneg (energy_nonneg p A hp) (mul_nonneg (by norm_num) (energy_nonneg p B hp))

theorem profile_energy_identity (p A B : C → ℝ) :
    (∑ c, p c*((A c-B c)^2+(A c)^2+(A c+B c)^2)/3)=profileEnergy p A B :=
  three_profile_energy p A B

/-- Both coordinates of the random-coefficient model are recovered by
the same deterministic constant. The full error uses the original mean;
the partial error uses the centered target, including omitted group means. -/
theorem component_recovery_bound {m : L → ℕ} (hm : ∀ l, 0 < m l)
    (g : (l : L) → C → Fin (m l)) (p : C → ℝ)
    (hp : ∀ c, 0 ≤ p c) (hmass : ∑ c, p c=1) (κ : ℝ) (hκ : 0 < κ)
    (hDS : ∀ (a₀ : ℝ) (a : (l : L) → Fin (m l) → ℝ),
      (∀ l, ∑ j, a l j=0) →
      κ*(a₀^2+∑ l, energy p (fun c ↦ a l (g l c))) ≤
        energy p (fun c ↦ a₀+∑ l, a l (g l c)))
    (S : Finset L) (fitβ β : Fin 2 → ℝ)
    (fit b : (l : L) → Fin (m l) → Fin 2 → ℝ)
    (hfit : ∀ l j, ∑ k, fit l k j=0) :
    profileEnergy p
      (fun c ↦ coefficient g S (fitβ 0) (fun l k ↦ fit l k 0) c-
        target g S (β 0) (fun l k ↦ b l k 0) c)
      (fun c ↦ coefficient g S (fitβ 1) (fun l k ↦ fit l k 1) c-
        target g S (β 1) (fun l k ↦ b l k 1) c) ≤
      (((Fintype.card L : ℝ)+1)/κ)*profileEnergy p
        (fun c ↦ coefficient g univ (fitβ 0) (fun l k ↦ fit l k 0) c-
          coefficient g univ (β 0) (fun l k ↦ b l k 0) c)
        (fun c ↦ coefficient g univ (fitβ 1) (fun l k ↦ fit l k 1) c-
          coefficient g univ (β 1) (fun l k ↦ b l k 1) c) := by
  have h₀ := scalar_recovery_bound hm g p hp hmass κ hκ hDS S (fitβ 0) (β 0)
    (fun l k ↦ fit l k 0) (fun l k ↦ b l k 0) (fun l ↦ hfit l 0)
  have h₁ := scalar_recovery_bound hm g p hp hmass κ hκ hDS S (fitβ 1) (β 1)
    (fun l k ↦ fit l k 1) (fun l k ↦ b l k 1) (fun l ↦ hfit l 1)
  unfold profileEnergy
  nlinarith

/-- Actual GLS/BLUP group arrays meet the centering premise for both
coordinates, including singular within-group fitted covariances. -/
theorem gls_blup_centered {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : L → ℕ} (X : Matrix ι (Fin 2) ℝ) (V : Matrix ι ι ℝ)
    (G : L → Matrix (Fin 2) (Fin 2) ℝ)
    (H : (l : L) → Fin (m l) → Matrix ι (Fin 2) ℝ)
    (hH : ∀ l, ∑ k, H l k=X)
    (hX : Function.Injective X.mulVec) (hV : V.PosDef) (y : ι → ℝ) :
    ∀ l j, ∑ k, (G l *ᵥ ((H l k).transpose *ᵥ
      (V⁻¹ *ᵥ (y-X *ᵥ (GLSProjections.estimator X V *ᵥ y))))) j=0 := by
  intro l j
  have h := congrFun (blup_group_sum_zero X V (G l) (H l) (hH l) hX hV y) j
  simpa only [Finset.sum_apply,Pi.zero_apply] using h

noncomputable def componentMSE {m : L → ℕ} (g : (l : L) → C → Fin (m l))
    (p : C → ℝ) (S : Finset L) (fitβ β : Fin 2 → ℝ)
    (fit b : (l : L) → Fin (m l) → Fin 2 → ℝ) : ℝ :=
  profileEnergy p
    (fun c ↦ coefficient g S (fitβ 0) (fun l k ↦ fit l k 0) c-
      target g S (β 0) (fun l k ↦ b l k 0) c)
    (fun c ↦ coefficient g S (fitβ 1) (fun l k ↦ fit l k 1) c-
      target g S (β 1) (fun l k ↦ b l k 1) c)

noncomputable def fullMSE {m : L → ℕ} (g : (l : L) → C → Fin (m l))
    (p : C → ℝ) (fitβ β : Fin 2 → ℝ)
    (fit b : (l : L) → Fin (m l) → Fin 2 → ℝ) : ℝ :=
  profileEnergy p
    (fun c ↦ coefficient g univ (fitβ 0) (fun l k ↦ fit l k 0) c-
      coefficient g univ (β 0) (fun l k ↦ b l k 0) c)
    (fun c ↦ coefficient g univ (fitβ 1) (fun l k ↦ fit l k 1) c-
      coefficient g univ (β 1) (fun l k ↦ b l k 1) c)

/-- This finite-sample statement uses the actual GLS/BLUP formulas, with
no centering, prediction-error or coefficient-recovery premise. -/
theorem gls_component_recovery {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : L → ℕ} (hm : ∀ l, 0 < m l)
    (g : (l : L) → C → Fin (m l)) (p : C → ℝ)
    (hp : ∀ c, 0 ≤ p c) (hmass : ∑ c, p c=1) (κ : ℝ) (hκ : 0 < κ)
    (hDS : ∀ (a₀ : ℝ) (a : (l : L) → Fin (m l) → ℝ),
      (∀ l, ∑ j, a l j=0) →
      κ*(a₀^2+∑ l, energy p (fun c ↦ a l (g l c))) ≤
        energy p (fun c ↦ a₀+∑ l, a l (g l c)))
    (X : Matrix ι (Fin 2) ℝ) (V : Matrix ι ι ℝ)
    (G : L → Matrix (Fin 2) (Fin 2) ℝ)
    (H : (l : L) → Fin (m l) → Matrix ι (Fin 2) ℝ)
    (hH : ∀ l, ∑ k, H l k=X)
    (hX : Function.Injective X.mulVec) (hV : V.PosDef) (y : ι → ℝ)
    (S : Finset L) (β : Fin 2 → ℝ) (b : (l : L) → Fin (m l) → Fin 2 → ℝ) :
    let fitβ := GLSProjections.estimator X V *ᵥ y
    let fit := fun l k ↦ G l *ᵥ ((H l k).transpose *ᵥ (V⁻¹ *ᵥ (y-X *ᵥ fitβ)))
    componentMSE g p S fitβ β fit b ≤
      (((Fintype.card L : ℝ)+1)/κ)*fullMSE g p fitβ β fit b := by
  exact component_recovery_bound hm g p hp hmass κ hκ hDS S _ β _ b
    (gls_blup_centered X V G H hH hX hV y)

/-- Triangular-array transfer of the derived two-coordinate recovery bound.
The full prediction consistency premise is the output of the ML/REML
prediction theorem. Cell counts and group counts may vary independently. -/
theorem component_consistency {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (c : ℕ → ℕ) (m : ℕ → L → ℕ)
    (hm : ∀ n l, 0 < m n l)
    (g : (n : ℕ) → (l : L) → Fin (c n) → Fin (m n l))
    (p : (n : ℕ) → Fin (c n) → ℝ)
    (hp : ∀ n j, 0 ≤ p n j) (hmass : ∀ n, ∑ j, p n j=1)
    (κ : ℝ) (hκ : 0 < κ)
    (hDS : ∀ n (a₀ : ℝ) (a : (l : L) → Fin (m n l) → ℝ),
      (∀ l, ∑ j, a l j=0) →
      κ*(a₀^2+∑ l, energy (p n) (fun j ↦ a l (g n l j))) ≤
        energy (p n) (fun j ↦ a₀+∑ l, a l (g n l j)))
    (S : Finset L) (fitβ β : ℕ → Ω → Fin 2 → ℝ)
    (fit b : (n : ℕ) → Ω → (l : L) → Fin (m n l) → Fin 2 → ℝ)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, ∀ l j, ∑ k, fit n ω l k j=0)
    (hfull : StochasticBounds.Small P
      (fun n ω ↦ fullMSE (g n) (p n) (fitβ n ω) (β n ω) (fit n ω) (b n ω))) :
    StochasticBounds.Small P
      (fun n ω ↦ componentMSE (g n) (p n) S (fitβ n ω) (β n ω) (fit n ω) (b n ω)) := by
  apply subset_consistency P _ _ (((Fintype.card L : ℝ)+1)/κ) (by positivity) hfull
  intro n
  filter_upwards [hfit n] with ω hω
  exact ⟨profile_energy_nonneg _ _ _ (hp n),
    component_recovery_bound (hm n) (g n) (p n) (hp n) (hmass n) κ hκ (hDS n)
      S (fitβ n ω) (β n ω) (fit n ω) (b n ω) hω⟩

end ComponentRecovery
end ResidualProcesses
