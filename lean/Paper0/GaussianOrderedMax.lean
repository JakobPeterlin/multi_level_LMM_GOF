import Paper0.PrefixMoment
import ResidualProcesses.GaussianSubspaces
import ResidualProcesses.EmpiricalBridge
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Data.Fin.Tuple.Sort

/-! Finite Gaussian reflection and ordered maxima for projected marks.
The reflection and midpoint arguments are shared with the companion paper.
Abel summation also applies to discontinuous weights and tied orderings. -/
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
namespace P0
namespace Reflection
variable {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype K]
  [LinearOrder K] [Nonempty K]

def firstHit (S : K → Ω → ℝ) (t : ℝ) (k : K) : Set Ω :=
  {ω | t < |S k ω| ∧ ∀ j<k, |S j ω| ≤ t}

theorem hit_measurable (S : K → Ω → ℝ) (hs : ∀ k, Measurable (S k)) (t : ℝ) (k : K) :
    MeasurableSet (firstHit S t k) := by
  apply MeasurableSet.inter (measurableSet_lt measurable_const (hs k).abs)
  have he : {ω | ∀ j<k, |S j ω| ≤ t} = ⋂ j, ⋂ (_ : j<k), {ω | |S j ω| ≤ t} := by ext; simp
  change MeasurableSet {ω | ∀ j<k, |S j ω| ≤ t}
  rw [he]
  exact MeasurableSet.iInter (fun j ↦ MeasurableSet.iInter
    (fun _ : j<k ↦ measurableSet_le (hs j).abs measurable_const))

theorem tail (S : K → Ω → ℝ) (hs : ∀ k, Measurable (S k)) (Z : Ω → ℝ) (hz : Measurable Z)
    (flip : K → Ω → Ω) (mp : ∀ k, MeasurePreserving (flip k) P P)
    (past : ∀ j k, j≤k → ∀ ω, S j (flip k ω)=S j ω)
    (last : ∀ k ω, Z (flip k ω)=2*S k ω-Z ω) (t : ℝ) :
    P {ω | t < univ.sup' univ_nonempty (fun k ↦ |S k ω|)} ≤ 2*P {ω | t < |Z ω|} := by
  classical
  let A := firstHit S t
  let B := {ω | t < |Z ω|}
  have mb : MeasurableSet B := measurableSet_lt measurable_const hz.abs
  have split (k) : P (A k) ≤ 2*P (A k ∩ B) := by
    have sub : A k ⊆ (A k ∩ B) ∪ (flip k ⁻¹' (A k ∩ B)) := by
      intro ω h
      by_cases hB : ω ∈ B
      · exact Or.inl ⟨h,hB⟩
      apply Or.inr
      have ha : flip k ω ∈ A k := ⟨by simpa [past k k le_rfl] using h.1,
        fun j hj ↦ by simpa [past j k hj.le] using h.2 j hj⟩
      refine ⟨ha,?_⟩
      change t < |Z (flip k ω)|
      rw [last]
      by_contra! no
      have hz' : |Z ω| ≤ t := le_of_not_gt hB
      have tri := abs_add_le (2*S k ω-Z ω) (Z ω)
      rw [sub_add_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at tri
      linarith [h.1]
    apply (measure_mono sub).trans
    apply (measure_union_le _ _).trans
    rw [(mp k).measure_preimage ((hit_measurable S hs t k).inter mb).nullMeasurableSet,two_mul]
  have cover : {ω | t < univ.sup' univ_nonempty (fun k ↦ |S k ω|)} ⊆ ⋃ k, A k := by
    intro ω hh
    obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' univ_nonempty (fun k ↦ |S k ω|)
    have hj' : t < |S j ω| := by simpa only [Set.mem_ofPred_eq,hj] using hh
    let hits := univ.filter (fun k ↦ t < |S k ω|)
    have ne : hits.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _,hj'⟩⟩
    let k := hits.min' ne
    have hk := hits.min'_mem ne
    refine mem_iUnion.mpr ⟨k,(mem_filter.mp hk).2,?_⟩
    intro i hi
    by_contra! hh
    exact hi.not_ge (hits.min'_le _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
  have dis : Pairwise (fun i j ↦ Disjoint (A i ∩ B) (A j ∩ B)) := by
    intro i j h; apply Set.disjoint_left.mpr
    intro ω hi hj
    rcases lt_or_gt_of_ne h with h|h
    · exact hi.1.1.not_ge (hj.1.2 i h)
    · exact hj.1.1.not_ge (hi.1.2 j h)
  calc _ ≤ P (⋃ k, A k) := measure_mono cover
       _ ≤ ∑ k, P (A k) := by simpa using measure_iUnion_le (μ:=P) A
       _ ≤ ∑ k, 2*P (A k ∩ B) := sum_le_sum (fun k _ ↦ split k)
       _ = 2*P (⋃ k, A k ∩ B) := by rw [← mul_sum,measure_iUnion dis
         (fun k ↦ (hit_measurable S hs t k).inter mb)]; simp
       _ ≤ _ := mul_le_mul_of_nonneg_left (measure_mono (iUnion_subset fun _ ↦ inter_subset_right)) (by positivity)

theorem second (S : K → Ω → ℝ) (hs : ∀ k, Measurable (S k)) (Z : Ω → ℝ) (hz : Measurable Z)
    (flip : K → Ω → Ω) (mp : ∀ k, MeasurePreserving (flip k) P P)
    (past : ∀ j k, j≤k → ∀ ω, S j (flip k ω)=S j ω)
    (last : ∀ k ω, Z (flip k ω)=2*S k ω-Z ω) :
    (∫⁻ ω, ENNReal.ofReal ((univ.sup' univ_nonempty (fun k ↦ |S k ω|))^2) ∂P) ≤
        2*(∫⁻ ω, ENNReal.ofReal (Z ω ^2) ∂P) := by
  let X := fun ω ↦ univ.sup' univ_nonempty (fun k ↦ |S k ω|)
  have hx ω : 0 ≤ X ω := (abs_nonneg _).trans
    (le_sup' (fun k ↦ |S k ω|) (mem_univ (Classical.arbitrary K)))
  have hm : Measurable X := by
    change Measurable (fun ω ↦ univ.sup' univ_nonempty (fun k ↦ |S k ω|))
    have eq : (fun ω ↦ univ.sup' univ_nonempty (fun k ↦ |S k ω|)) =
        univ.sup' univ_nonempty (fun k ω ↦ |S k ω|) := by funext ω; simp only [Finset.sup'_apply]
    rw [eq]; exact Finset.measurable_sup' univ_nonempty (fun k _ ↦ (hs k).abs)
  rw [lintegral_eq_lintegral_meas_lt P (ae_of_all _ (fun ω ↦ sq_nonneg (X ω))) (hm.pow_const 2).aemeasurable,
    lintegral_eq_lintegral_meas_lt P (ae_of_all _ (fun ω ↦ sq_nonneg (Z ω))) (hz.pow_const 2).aemeasurable,
    ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞)≠∞)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have nn : 0≤t := le_of_lt ht
  have eq₁ : {ω | t < X ω^2} = {ω | Real.sqrt t < X ω} := by
    ext ω; exact (Real.sqrt_lt nn (hx ω)).symm
  have eq₂ : {ω | t < Z ω^2} = {ω | Real.sqrt t < |Z ω|} := by
    ext ω; change (t < Z ω^2) ↔ Real.sqrt t < |Z ω|; simpa only [sq_abs] using (Real.sqrt_lt nn (abs_nonneg (Z ω))).symm
  rw [eq₁,eq₂]; exact tail S hs Z hz flip mp past last _
end Reflection
end P0

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
namespace P0
namespace GaussianPrefix
open ResidualProcesses GaussianSubspaces RandomLMMKernels
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem orthogonal_preserves (U : Matrix ι ι ℝ) (hu : U*U.transpose=1) :
    MeasurePreserving (fun x ↦ U *ᵥ x) (standardNormalLaw ι) (standardNormalLaw ι) := by
  have law := orthonormal_coordinates_law id measurable_id (HasLaw.id (μ:=standardNormalLaw ι))
    U.transpose (by simpa using hu)
  refine ⟨measurable_pi_iff.mpr (fun i ↦ ?_),?_⟩
  · change Measurable (fun x : ι → ℝ ↦ ∑ j, U i j*x j)
    fun_prop
  · simpa using law.map_eq

def signAt {n : ℕ} (order : Fin n ≃ ι) (k : ℕ) (i : ι) : ℝ :=
  if (order.symm i).val<k then 1 else -1

def reflectAt {n : ℕ} (order : Fin n ≃ ι) (k : ℕ) (x : ι → ℝ) (i : ι) := signAt order k i*x i

def prefixSum {n : ℕ} (order : Fin n ≃ ι) (k : ℕ) (x : ι → ℝ) :=
  ∑ i, if (order.symm i).val<k then x i else 0

theorem flip_preserves {n : ℕ} (order : Fin n ≃ ι) (k : ℕ) :
    MeasurePreserving (reflectAt order k) (standardNormalLaw ι) (standardNormalLaw ι) := by
  let U := Matrix.diagonal (signAt order k)
  have hu : U*U.transpose=1 := by
    simp only [U,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]; congr 1; funext i
    unfold signAt; split <;> norm_num
  have eq : (fun x ↦ U *ᵥ x) = reflectAt order k := by
    funext x i; exact Matrix.mulVec_diagonal _ _ _
  rw [← eq]; exact orthogonal_preserves U hu

omit [DecidableEq ι] in
theorem total_moment :
    (∫ x, (∑ i, x i)^2 ∂(standardNormalLaw ι)) = Fintype.card ι := by
  let P := standardNormalLaw ι
  let f := fun (x : ι → ℝ) ↦ ∑ i, x i
  have mem : MemLp f 2 P := memLp_finsetSum _ (fun i _ ↦ (standard_normal_coordinate_law i).hasGaussianLaw.memLp_two)
  have hmean : (∫ x, f x ∂P)=0 := by
    dsimp [f,P]; rw [integral_finsetSum _ (fun i _ ↦ (standard_normal_coordinate_law i).hasGaussianLaw.integrable)]
    simp [(standard_normal_coordinate_law _).integral_eq]
  have hcov := EmpiricalBridge.weighted_normal_covariance _ (standard_normal_independent ι)
    standard_normal_coordinate_law (fun _ ↦ 1) (fun _ ↦ 1)
  simp only [one_mul, sum_const,card_univ,nsmul_eq_mul,mul_one] at hcov
  change cov[f,f;P] = _ at hcov
  rw [covariance_self mem.aemeasurable,variance_eq_sub mem,hmean] at hcov
  simpa [f,P] using hcov

theorem prefix_moment {n : ℕ} (order : Fin n ≃ ι) :
    (∫⁻ x, ENNReal.ofReal ((univ.sup' univ_nonempty (fun k : Fin (n+1) ↦
       |prefixSum order k x|))^2) ∂(standardNormalLaw ι)) ≤ 2*Fintype.card ι := by
  let S (k : Fin (n+1)) (x : ι → ℝ) := prefixSum order k x
  let Z := fun (x : ι → ℝ) ↦ ∑ i, x i
  have hs k : Measurable (S k) := Finset.measurable_sum _ (fun i _ ↦ by
    by_cases h : (order.symm i).val<k.val <;> simp [h,measurable_pi_apply])
  have hz : Measurable Z := Finset.measurable_sum _ (fun i _ ↦ measurable_pi_apply i)
  have past (j k : Fin (n+1)) (hj : j ≤ k) x : S j (reflectAt order k x)=S j x := by
    apply sum_congr rfl; intro i _
    by_cases h : (order.symm i).val<j.val
    · simp [h, reflectAt,signAt,show (order.symm i).val<k.val from lt_of_lt_of_le h hj]
    · simp [h]
  have last (k : Fin (n+1)) (x) : Z (reflectAt order k x)=2*S k x-Z x := by
    dsimp [Z,S,prefixSum]; rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl; intro i _; unfold reflectAt signAt; split <;> ring
  have H := Reflection.second S hs Z hz (fun k x ↦ reflectAt order k x) (fun k ↦ flip_preserves order k)
    past last
  have hm : MemLp Z 2 (standardNormalLaw ι) := memLp_finsetSum _ (fun i _ ↦
    (standard_normal_coordinate_law i).hasGaussianLaw.memLp_two)
  rw [← ofReal_integral_eq_lintegral_ofReal hm.integrable_sq (ae_of_all _ (fun _ ↦ sq_nonneg _))] at H
  simpa only [S,Z,total_moment,ENNReal.ofReal_natCast] using H
end GaussianPrefix
end P0

open MeasureTheory ProbabilityTheory Matrix Finset
namespace P0
namespace ProjectionMaximum
open ResidualProcesses GaussianSubspaces RandomLMMKernels
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [Nonempty K]

noncomputable def peak (s : K → ι → ℝ) (x : ι → ℝ) :=
  univ.sup' univ_nonempty (fun k ↦ |s k ⬝ᵥ x|)

theorem measurable_peak (s : K → ι → ℝ) : Measurable (peak s) := by
  have eq : peak s = univ.sup' univ_nonempty (fun k (x : ι → ℝ) ↦ |s k ⬝ᵥ x|) := by
    funext x; simp only [peak,Finset.sup'_apply]
  rw [eq]; apply Finset.measurable_sup'; intro k _; unfold dotProduct; fun_prop

theorem integrable_peak (s : K → ι → ℝ) :
    Integrable (fun x ↦ (peak s x)^2) (standardNormalLaw ι) := by
  let P := standardNormalLaw ι
  have hi k : MemLp (fun x : ι → ℝ ↦ s k ⬝ᵥ x) 2 P := memLp_finsetSum _ (fun i _ ↦
    (standard_normal_coordinate_law i).hasGaussianLaw.memLp_two.const_mul (s k i))
  apply (integrable_finsetSum univ (fun k _ ↦ (hi k).integrable_sq)).mono'
    ((measurable_peak s).pow_const 2).aestronglyMeasurable
  apply ae_of_all; intro x
  obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' univ_nonempty (fun k ↦ |s k ⬝ᵥ x|)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),peak,hk,sq_abs]
  exact single_le_sum (fun j _ ↦ sq_nonneg (s j ⬝ᵥ x)) (mem_univ k)

theorem contract (R : Matrix ι ι ℝ) (hRt : R.transpose=R) (hR : R*R=R)
    (s : K → ι → ℝ) :
    (∫ x, (peak s (R *ᵥ x))^2 ∂(standardNormalLaw ι)) ≤
      ∫ x, (peak s x)^2 ∂(standardNormalLaw ι) := by
  let U := R+R-1
  have hu : U*U.transpose=1 := by
    simp only [U,Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_one,hRt,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,hR]
    abel
  let g := fun x ↦ U *ᵥ x
  let P := standardNormalLaw ι
  have mp : MeasurePreserving g P P := GaussianPrefix.orthogonal_preserves U hu
  let F := fun x ↦ (peak s x)^2
  have hi : Integrable F P := integrable_peak s
  have hi' : Integrable (fun x ↦ F (g x)) P := mp.integrable_comp_of_integrable hi
  have eq : (∫ x, F (g x) ∂P) = ∫ x, F x ∂P := by
    have m : AEStronglyMeasurable F (Measure.map g P) := mp.map_eq.symm ▸ hi.aestronglyMeasurable
    rw [← integral_map mp.measurable.aemeasurable m,mp.map_eq]
  have midpoint (x : ι → ℝ) : (peak s (R *ᵥ x))^2 ≤ (F x + F (g x))/2 := by
    obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' univ_nonempty (fun k ↦ |s k ⬝ᵥ (R *ᵥ x)|)
    have hx := le_sup' (fun k ↦ |s k ⬝ᵥ x|) (mem_univ k)
    have hg := le_sup' (fun k ↦ |s k ⬝ᵥ g x|) (mem_univ k)
    change _ ≤ peak s x at hx
    change _ ≤ peak s (g x) at hg
    have sum : s k ⬝ᵥ x + s k ⬝ᵥ g x = 2*(s k ⬝ᵥ (R *ᵥ x)) := by
      simp [g,U,Matrix.sub_mulVec,Matrix.add_mulVec,dotProduct_sub,dotProduct_add]; ring
    have hh := abs_add_le (s k ⬝ᵥ x) (s k ⬝ᵥ g x)
    rw [sum,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    have h : |s k ⬝ᵥ (R *ᵥ x)| ≤ (peak s x + peak s (g x))/2 := by linarith
    have nn : 0 ≤ (peak s x+peak s (g x))/2 := (abs_nonneg _).trans h
    have sq := pow_le_pow_left₀ (abs_nonneg _) h 2
    change (univ.sup' _ _)^2 ≤ _
    rw [hk]; dsimp only [F]; nlinarith [sq_nonneg (peak s x-peak s (g x))]
  calc _ ≤ ∫ x, (F x+F (g x))/2 ∂P := integral_mono_of_nonneg (ae_of_all _ (fun _ ↦ sq_nonneg _))
              ((hi.add hi').div_const _) (ae_of_all _ midpoint)
       _ = _ := by rw [integral_div,integral_add hi hi',eq]; ring
end ProjectionMaximum
end P0

open Matrix Finset
namespace P0
namespace OrderedWeights
open GaussianPrefix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def extend {n : ℕ} (order : Fin n ≃ ι) (x : ι → ℝ) (i : ℕ) : ℝ :=
  if hi : i<n then x (order ⟨i,hi⟩) else 0

theorem prefix_range {n : ℕ} (order : Fin n ≃ ι) (x : ι → ℝ) (k : ℕ) (hk : k≤n) :
    (∑ j ∈ range k, extend order x j) = prefixSum order k x := by
  induction k with
  | zero => simp [prefixSum]
  | succ k ih =>
    have hkn : k<n := by omega
    rw [sum_range_succ,ih (by omega),extend,dite_eq_left hkn]
    unfold prefixSum
    let j : ι := order ⟨k,hkn⟩
    rw [← show (∑ i : ι, if i=j then x i else 0) = x (order ⟨k,hkn⟩) by simp [j],
      ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    have he : (order.symm i).val = k ↔ i=j := by
      change _ ↔ i=order ⟨k,hkn⟩
      rw [← order.symm_apply_eq]; exact ⟨fun h ↦ Fin.ext h,fun h ↦ congrArg Fin.val h⟩
    by_cases h : (order.symm i).val<k
    · simp [h,show (order.symm i).val<k+1 by omega,show i≠j from fun e ↦ h.ne (he.mpr e)]
    · by_cases e : i=j
      · simp [e,j]
      · have h' := he.not.mpr e; simp [h,e,show ¬(order.symm i).val<k+1 by omega]

theorem dominated {n : ℕ} (order : Fin n ≃ ι) (s x : ι → ℝ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (hm : Antitone (s ∘ order)) :
    |s ⬝ᵥ x| ≤ univ.sup' univ_nonempty (fun k : Fin (n+1) ↦ |prefixSum order k x|) := by
  let M := univ.sup' univ_nonempty (fun k : Fin (n+1) ↦ |prefixSum order k x|)
  have pref k (hk : k ≤ n) : |∑ j ∈ range k, extend order x j| ≤ M := by
    rw [prefix_range order x k hk]
    exact le_sup' (fun l : Fin (n+1) ↦ |prefixSum order l x|) (mem_univ ⟨k,by omega⟩)
  have hb i : 0 ≤ extend order s i ∧ extend order s i ≤ 1 := by
    unfold extend; split <;> simp [hs]
  have hn : Antitone (extend order s) := by
    intro i j hij
    by_cases hj : j<n
    · have hi : i<n := by omega
      simp only [extend,dite_eq_left hi,dite_eq_left hj]
      exact hm (show (⟨i,hi⟩ : Fin n)≤⟨j,hj⟩ from hij)
    · simpa [extend,hj] using (hb i).1
  have total := prefix_range order (fun i ↦ s i*x i) n le_rfl
  have eq : (∑ i ∈ range n, extend order s i*extend order x i) = s ⬝ᵥ x := by
    calc _ = ∑ i ∈ range n, extend order (fun j ↦ s j*x j) i := by
            apply sum_congr rfl; intro i hi; simp [extend,mem_range.mp hi]
         _ = _ := by rw [total]; simp [prefixSum,dotProduct]
  rw [← eq]
  exact PrefixMoment.weighted_le _ _ _ M ((abs_nonneg _).trans (pref 0 (Nat.zero_le _))) hb hn
    (fun k hk ↦ by simpa [PrefixMoment.partialSum] using pref k hk)

omit [DecidableEq ι] in
/-- Ties in the ordering may be resolved by any sorting permutation. -/
theorem sorted (u : ι → ℝ) : ∃ order : Fin (Fintype.card ι) ≃ ι, Monotone (u ∘ order) := by
  classical
  let e := (Fintype.equivFin ι).symm
  exact ⟨(Tuple.sort (u ∘ e)).trans e,Tuple.monotone_sort (u ∘ e)⟩
end OrderedWeights
end P0
