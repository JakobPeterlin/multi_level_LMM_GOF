import Paper0.ProfileGrid

/-! The linearly interpolated empirical 5th and 95th percentiles in a
complete profile design. Repetition and arbitrary ordering of the rows
leave an eventually constant central range, including at exact cut points. -/
open Finset
namespace P0.ProfilePercentiles

def repeated {d : ℕ} (x : Fin d → ℝ) (m : ℕ) (i : Fin (d*m)) := x (finProdFinEquiv.symm i).1

theorem sorted_repeat {d m : ℕ} (x : Fin d → ℝ) (i : Fin (d*m)) :
    (repeated x m) (Tuple.sort (repeated x m) i) = x (Tuple.sort x (finProdFinEquiv.symm i).1) := by
  let e : Equiv.Perm (Fin (d*m)) := finProdFinEquiv.symm.trans (((Tuple.sort x).prodCongr (Equiv.refl (Fin m))).trans finProdFinEquiv)
  have step (k : Fin (d*m)) : repeated x m (e k) = x (Tuple.sort x (finProdFinEquiv.symm k).1) := by
    simp [e,repeated]
  have mono : Monotone ((repeated x m) ∘ e) := by
    intro i j hij; simp only [Function.comp_apply,step]
    apply Tuple.monotone_sort x
    change i.val/m ≤ j.val/m
    exact Nat.div_le_div_right hij
  have eq := (Tuple.comp_sort_eq_comp_iff_monotone (f:=repeated x m) (σ:=e)).mpr mono
  exact (congrFun eq i).symm.trans (step i)

noncomputable def nth {d : ℕ} (x : Fin d → ℝ) (k : ℕ) := if h : k < d then x (Tuple.sort x ⟨k,h⟩) else 0

theorem nth_repeat {d m : ℕ} (x : Fin d → ℝ) (p : Equiv.Perm (Fin (d*m))) {k : ℕ} (hk : k < d*m) :
    nth ((repeated x m) ∘ p) k = nth x (k/m) := by
  let j : Fin (d*m) := ⟨k,hk⟩
  have h : k/m < d := (finProdFinEquiv.symm j).1.isLt
  simp only [nth,dite_eq_left hk,dite_eq_left h]
  have eq := congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f:=repeated x m) (σ:=p)) j
  exact eq.trans (sorted_repeat x j)

/-- Type 7 at level l/20 uses the interpolated zero-based index l(N-1)/20. -/
noncomputable def quantile {N : ℕ} (l : ℕ) (y : Fin N → ℝ) :=
  let k := l*(N-1)
  let f := ((k%20:ℕ):ℝ)/20
  (1-f)*nth y (k/20)+f*nth y (k/20+1)

noncomputable def profileValue {d : ℕ} (l : ℕ) (x : Fin d → ℝ) :=
  let h := l*d/20
  let f := ((20-l:ℕ):ℝ)/20
  if l*d%20=0 then (1-f)*nth x (h-1)+f*nth x h else nth x h

/-- Integer interpolation indices after repetition. The arithmetic is
uniform over all interior twentieths, so both empirical percentiles use
the same finite-sample cutoff. -/
theorem indices {l d m : ℕ} (hl : 0 < l) (hl' : l < 20) (hd : 0 < d) (hm : 20 ≤ m) :
    let k := l*(d*m-1)
    let h := l*d/20
    k/20+1 < d*m ∧
    (if l*d%20=0 then k/20/m=h-1 ∧ (k/20+1)/m=h ∧ k%20=20-l
     else k/20/m=h ∧ (k/20+1)/m=h) := by
  dsimp only
  let h := l*d/20
  let r := l*d%20
  let k := l*(d*m-1)
  have dm : 0 < d*m := Nat.mul_pos hd (by omega)
  have rlt : r < 20 := Nat.mod_lt _ (by decide)
  have ld : l*d = 20*h+r := by dsimp [h,r]; omega
  have kp : k+l=(20*h)*m+r*m := by
    rw [← Nat.add_mul,← ld]; dsimp [k]; rw [Nat.mul_assoc,← Nat.mul_succ,show (d*m-1).succ=d*m by omega]
  have size : l*(d*m-1)/20+1 < d*m := by
    have hle := Nat.mul_le_mul_right (d*m-1) (show l ≤ 19 by omega)
    have dml : 20 ≤ d*m := hm.trans (by simpa using Nat.mul_le_mul_right m (show 1 ≤ d by omega))
    omega
  refine ⟨size,?_⟩
  change (if r=0 then k/20/m=h-1 ∧ (k/20+1)/m=h ∧ k%20=20-l else k/20/m=h ∧ (k/20+1)/m=h)
  have mulEq : 20*h*m=20*(h*m) := Nat.mul_assoc ..
  rw [mulEq] at kp
  split_ifs with z
  · have hp : 0 < h := by have pos := Nat.mul_pos hl hd; omega
    have hm' : 0 < m := by omega
    rw [z,zero_mul,add_zero] at kp
    have a : k/20+1=h*m := by omega
    have b : k/20=(h-1)*m+(m-1) := by
      have e : h*m=(h-1)*m+m := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    rw [a,b,Nat.mul_comm (h-1) m,Nat.mul_add_div hm',Nat.div_eq_of_lt (show m-1 < m by omega),Nat.mul_div_cancel _ hm']
    omega
  · have lb : m ≤ r*m := by simpa using Nat.mul_le_mul_right m (show 1 ≤ r by omega)
    have ub : r*m ≤ 19*m := Nat.mul_le_mul_right m (show r ≤ 19 by omega)
    have h1 : h*m ≤ k/20 := by omega
    have h2 : k/20+1 < (h+1)*m := by rw [Nat.succ_mul]; omega
    have atRank (j : ℕ) (a : h*m ≤ j) (b : j < (h+1)*m) : j/m=h := by
      apply Nat.le_antisymm
      · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr b)
      · exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr a
    exact ⟨atRank _ h1 (by omega),atRank _ (by omega) h2⟩

theorem stable {d m l : ℕ} (x : Fin d → ℝ) (p : Equiv.Perm (Fin (d*m)))
    (hl : 0 < l) (hl' : l < 20) (hd : 0 < d) (hm : 20 ≤ m) :
    quantile l ((repeated x m) ∘ p)=profileValue l x := by
  obtain ⟨hk,hr⟩ := indices hl hl' hd hm
  dsimp only [quantile,profileValue]
  rw [nth_repeat x p (Nat.lt_of_succ_lt hk),nth_repeat x p hk]
  split_ifs at hr ⊢ with h
  · rw [hr.1,hr.2.1,hr.2.2]
  · rw [hr.1,hr.2]; ring
end P0.ProfilePercentiles
