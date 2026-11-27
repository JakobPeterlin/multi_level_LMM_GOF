import ResidualProcesses.ComponentRecovery

/-! Raw repeated observations, cell weights, and actual design matrices for
the three-profile component-recovery argument. -/

open Matrix Finset MeasureTheory Filter Topology
open scoped BigOperators

namespace ResidualProcesses
namespace ThreeProfileDesign

open ComponentPrediction ComponentRecovery PredictionMatrices

variable {C L : Type*} [Fintype C] [Fintype L] [DecidableEq C] [DecidableEq L]

abbrev Obs (s : C → ℕ) := (c : C) × (Fin (s c) × Fin 3)

def profile (j : Fin 3) : ℝ := (j.val : ℝ)-1

noncomputable def size (s : C → ℕ) : ℝ := 3*∑ c, (s c : ℝ)

noncomputable def weight (s : C → ℕ) (c : C) : ℝ := 3*(s c : ℝ)/size s

theorem size_eq_card (s : C → ℕ) : size s=(Fintype.card (Obs s) : ℝ) := by
  simp only [size,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,← Finset.sum_mul]
  ring

theorem size_pos [Nonempty C] (s : C → ℕ) (hs : ∀ c, 0 < s c) : 0 < size s := by
  unfold size
  apply mul_pos (by norm_num)
  exact Finset.sum_pos (fun c _ ↦ by exact_mod_cast hs c) Finset.univ_nonempty

theorem weight_nonneg (s : C → ℕ) (c : C) : 0 ≤ weight s c := by
  unfold weight size
  positivity

theorem weight_sum (s : C → ℕ) (hn : 0 < size s) : ∑ c, weight s c=1 := by
  simp only [weight,← Finset.sum_div,← Finset.mul_sum]
  exact div_self hn.ne'

noncomputable def cellSignal (s : C → ℕ) (A B : C → ℝ) (i : Obs s) : ℝ :=
  A i.1+B i.1*profile i.2.2

/-- The cell representation is exactly the raw-observation MSE, with
arbitrary positive integer replications and arbitrary cell weights. -/
theorem observation_energy (s : C → ℕ) (A B : C → ℝ) :
    sqNorm (cellSignal s A B)/size s=profileEnergy (weight s) A B := by
  have hsum : sqNorm (cellSignal s A B)=
      ∑ c, (s c : ℝ)*((A c-B c)^2+(A c)^2+(A c+B c)^2) := by
    simp only [sqNorm,Fintype.sum_sigma,Fintype.sum_prod_type,cellSignal]
    apply sum_congr rfl
    intro c _
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,
      profile,Nat.cast_zero,Nat.cast_add,Nat.cast_one]
    simp
    ring
  rw [hsum,← profile_energy_identity,Finset.sum_div]
  apply sum_congr rfl
  intro c _
  unfold weight
  ring

noncomputable def fixedDesign (s : C → ℕ) : Matrix (Obs s) (Fin 2) ℝ :=
  fun i j ↦ if j=0 then 1 else profile i.2.2

theorem fixed_design_mul (s : C → ℕ) (β : Fin 2 → ℝ) (i : Obs s) :
    (fixedDesign s *ᵥ β) i=β 0+β 1*profile i.2.2 := by
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,fixedDesign,mul_comm]

theorem fixed_design_injective [Nonempty C] (s : C → ℕ) (hs : ∀ c, 0 < s c) :
    Function.Injective (fixedDesign s).mulVec := by
  let c : C := Classical.choice inferInstance
  let k : Fin (s c) := ⟨0,hs c⟩
  intro β γ heq
  have h₀ := congrFun heq ⟨c,k,1⟩
  have h₁ := congrFun heq ⟨c,k,2⟩
  simp only [fixed_design_mul,profile] at h₀ h₁
  norm_num at h₀ h₁
  funext j
  fin_cases j
  · exact h₀
  · change β 1=γ 1
    linarith

noncomputable def groupDesign {m : L → ℕ} (s : C → ℕ)
    (g : (l : L) → C → Fin (m l)) (l : L) (k : Fin (m l)) :
    Matrix (Obs s) (Fin 2) ℝ := fun i j ↦ if g l i.1=k then fixedDesign s i j else 0

theorem group_design_sum {m : L → ℕ} (s : C → ℕ)
    (g : (l : L) → C → Fin (m l)) (l : L) :
    ∑ k, groupDesign s g l k=fixedDesign s := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.sum_apply,groupDesign]
  simp

theorem group_design_mul {m : L → ℕ} (s : C → ℕ)
    (g : (l : L) → C → Fin (m l)) (l : L)
    (b : Fin (m l) → Fin 2 → ℝ) (i : Obs s) :
    (∑ k, groupDesign s g l k *ᵥ b k) i=
      b (g l i.1) 0+b (g l i.1) 1*profile i.2.2 := by
  simp only [Finset.sum_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,groupDesign]
  simp only [ite_mul,zero_mul,← ite_add]
  simp [fixedDesign,mul_comm,Finset.sum_add_distrib]

noncomputable def mean {m : L → ℕ} (s : C → ℕ)
    (g : (l : L) → C → Fin (m l)) (S : Finset L)
    (β : Fin 2 → ℝ) (b : (l : L) → Fin (m l) → Fin 2 → ℝ) : Obs s → ℝ :=
  fixedDesign s *ᵥ β+∑ l ∈ S, ∑ k, groupDesign s g l k *ᵥ b l k

theorem mean_cell_signal {m : L → ℕ} (s : C → ℕ)
    (g : (l : L) → C → Fin (m l)) (S : Finset L)
    (β : Fin 2 → ℝ) (b : (l : L) → Fin (m l) → Fin 2 → ℝ) :
    mean s g S β b=cellSignal s
      (coefficient g S (β 0) (fun l k ↦ b l k 0))
      (coefficient g S (β 1) (fun l k ↦ b l k 1)) := by
  funext i
  have hg l : (∑ k, (groupDesign s g l k *ᵥ b l k) i)=
      b l (g l i.1) 0+b l (g l i.1) 1*profile i.2.2 := by
    simpa only [Finset.sum_apply] using group_design_mul s g l (b l) i
  simp only [mean,Pi.add_apply,Finset.sum_apply,fixed_design_mul]
  simp_rw [hg]
  simp only [cellSignal,coefficient,Finset.sum_add_distrib,← Finset.sum_mul]
  ring

theorem full_mse_identity {m : L → ℕ} (s : C → ℕ)
    (g : (l : L) → C → Fin (m l)) (fitβ β : Fin 2 → ℝ)
    (fit b : (l : L) → Fin (m l) → Fin 2 → ℝ) :
    sqNorm (mean s g univ fitβ fit-mean s g univ β b)/size s=
      fullMSE g (weight s) fitβ β fit b := by
  rw [mean_cell_signal,mean_cell_signal]
  have he : cellSignal s (coefficient g univ (fitβ 0) (fun l k ↦ fit l k 0))
      (coefficient g univ (fitβ 1) (fun l k ↦ fit l k 1))-
      cellSignal s (coefficient g univ (β 0) (fun l k ↦ b l k 0))
        (coefficient g univ (β 1) (fun l k ↦ b l k 1))=
      cellSignal s
        (fun c ↦ coefficient g univ (fitβ 0) (fun l k ↦ fit l k 0) c-
          coefficient g univ (β 0) (fun l k ↦ b l k 0) c)
        (fun c ↦ coefficient g univ (fitβ 1) (fun l k ↦ fit l k 1) c-
          coefficient g univ (β 1) (fun l k ↦ b l k 1) c) := by
    funext i
    simp only [cellSignal,Pi.sub_apply]
    ring
  rw [he,observation_energy]
  rfl

noncomputable def centeredBeta {m : L → ℕ} (β : Fin 2 → ℝ)
    (b : (l : L) → Fin (m l) → Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun j ↦ β j+∑ l, average (fun k ↦ b l k j)

noncomputable def centeredEffects {m : L → ℕ}
    (b : (l : L) → Fin (m l) → Fin 2 → ℝ) : (l : L) → Fin (m l) → Fin 2 → ℝ :=
  fun l k j ↦ b l k j-average (fun k ↦ b l k j)

theorem target_mean_cell_signal {m : L → ℕ} (s : C → ℕ)
    (g : (l : L) → C → Fin (m l)) (S : Finset L)
    (β : Fin 2 → ℝ) (b : (l : L) → Fin (m l) → Fin 2 → ℝ) :
    mean s g S (centeredBeta β b) (centeredEffects b)=cellSignal s
      (target g S (β 0) (fun l k ↦ b l k 0))
      (target g S (β 1) (fun l k ↦ b l k 1)) := by
  rw [mean_cell_signal]
  rfl

theorem component_mse_identity {m : L → ℕ} (s : C → ℕ)
    (g : (l : L) → C → Fin (m l)) (S : Finset L) (fitβ β : Fin 2 → ℝ)
    (fit b : (l : L) → Fin (m l) → Fin 2 → ℝ) :
    sqNorm (mean s g S fitβ fit-mean s g S (centeredBeta β b) (centeredEffects b))/size s=
      componentMSE g (weight s) S fitβ β fit b := by
  rw [mean_cell_signal,target_mean_cell_signal]
  have he (A B A' B' : C → ℝ) :
      cellSignal s A B-cellSignal s A' B'=cellSignal s (fun c ↦ A c-A' c) (fun c ↦ B c-B' c) := by
    funext i
    simp only [cellSignal,Pi.sub_apply]
    ring
  rw [he,observation_energy]
  rfl

noncomputable def groupCovariance {m : L → ℕ} (s : C → ℕ)
    (g : (l : L) → C → Fin (m l)) (G : L → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Obs s) (Obs s) ℝ :=
  ∑ l, ∑ k, groupDesign s g l k*G l*(groupDesign s g l k).transpose

/-- The full component prediction is exactly the prediction in the
matrix likelihood theorem, for independent groups within each factor. -/
theorem prediction_mean_eq {m : L → ℕ} (s : C → ℕ)
    (g : (l : L) → C → Fin (m l)) (G : L → Matrix (Fin 2) (Fin 2) ℝ)
    (V : Matrix (Obs s) (Obs s) ℝ) (t : ℝ)
    (hV : V=t • 1+groupCovariance s g G) (fitβ : Fin 2 → ℝ) (y : Obs s → ℝ) :
    prediction (fixedDesign s) V t fitβ y=mean s g univ fitβ
      (fun l k ↦ G l *ᵥ ((groupDesign s g l k).transpose *ᵥ (V⁻¹ *ᵥ (y-fixedDesign s *ᵥ fitβ)))) := by
  have ha : V-t • 1=groupCovariance s g G := by rw [hV,add_sub_cancel_left]
  simp only [prediction,ha,mean,groupCovariance,Matrix.sum_mulVec,← Matrix.mulVec_mulVec]

/-- Complete finite observation-level component bound from the actual
design, covariance, GLS fit and BLUPs. Counts, centering, target correction,
profile orthogonality and the full-prediction identity are all derived. -/
theorem gls_raw_component_bound [Nonempty C] {m : L → ℕ}
    (s : C → ℕ) (hs : ∀ c, 0 < s c) (hm : ∀ l, 0 < m l)
    (g : (l : L) → C → Fin (m l)) (κ : ℝ) (hκ : 0 < κ)
    (hDS : ∀ (a₀ : ℝ) (a : (l : L) → Fin (m l) → ℝ),
      (∀ l, ∑ j, a l j=0) →
      κ*(a₀^2+∑ l, energy (weight s) (fun c ↦ a l (g l c))) ≤
        energy (weight s) (fun c ↦ a₀+∑ l, a l (g l c)))
    (G : L → Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Obs s) (Obs s) ℝ)
    (t : ℝ) (hV : V=t • 1+groupCovariance s g G) (hpos : V.PosDef)
    (y : Obs s → ℝ) (S : Finset L) (β : Fin 2 → ℝ)
    (b : (l : L) → Fin (m l) → Fin 2 → ℝ) :
    let fitβ := GLSProjections.estimator (fixedDesign s) V *ᵥ y
    let fit := fun l k ↦ G l *ᵥ ((groupDesign s g l k).transpose *ᵥ
      (V⁻¹ *ᵥ (y-fixedDesign s *ᵥ fitβ)))
    sqNorm (mean s g S fitβ fit-mean s g S (centeredBeta β b) (centeredEffects b))/size s ≤
      (((Fintype.card L : ℝ)+1)/κ)*
        (sqNorm (prediction (fixedDesign s) V t fitβ y-mean s g univ β b)/size s) := by
  dsimp only
  rw [component_mse_identity,prediction_mean_eq s g G V t hV,full_mse_identity]
  exact gls_component_recovery hm g (weight s) (weight_nonneg s) (weight_sum s (size_pos s hs))
    κ hκ hDS (fixedDesign s) V G (groupDesign s g) (group_design_sum s g)
    (fixed_design_injective s hs) hpos y S β b

end ThreeProfileDesign
end ResidualProcesses
