import Paper0.GaussianOrderedMax
import Paper0.TildeBL
import Paper0.ScoreEnvelope
import ResidualProcesses.BoundedProcesses

/-! Conditional comparison of Gaussian draws and rotations in the product
supremum norm. Each column may have its own ordering and weight function. -/
open Matrix Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace P0.OrderedGaussianBound
open ResidualProcesses BoundedProcesses GaussianSubspaces ProjectedLikelihood RandomLMMKernels
  PredictionMatrices GeneralProjection ProjectedMoments TildeRepresentation TildeCalibration TildeBL DimensionRadialCalibration
open GaussianPrefix ProjectionMaximum RadialGeneral

variable {N k : ℕ} {J T : Type*} [Fintype J]

def cut (order : Fin N ≃ Fin N) (k : Fin (N+1)) (i : Fin N) : ℝ :=
  if (order.symm i).val < k.val then 1 else 0

theorem cut_prefix (o : Fin N ≃ Fin N) (k : Fin (N+1)) (x : Fin N → ℝ) :
    cut o k ⬝ᵥ x = prefixSum o k x := by
  unfold cut dotProduct prefixSum; apply sum_congr rfl
  intro i _; split <;> simp_all

theorem gaussian_max (o : Fin N ≃ Fin N) (W : Matrix (Fin N) (Fin k) ℝ) :
    (∫ z, (peak (cut o) (noiseProjection W (noFixed N) *ᵥ z))^2 ∂(standardNormalLaw (Fin N))) ≤ 2*N := by
  have h := prefix_moment o
  have eq x : (univ.sup' univ_nonempty (fun j : Fin (N+1) ↦ |prefixSum o j x|)) = peak (cut o) x := by
    simp only [peak,cut_prefix]
  simp_rw [eq] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_peak (cut o)) (ae_of_all _ (fun _ ↦ sq_nonneg _))] at h
  apply (contract _ (residual_matrix_symmetric _) (residual_matrix_idempotent _) (cut o)).trans
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤2*(N:ℝ))).mp
  simpa only [Fintype.card_fin,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast] using h

theorem radial_second (W : Matrix (Fin N) (Fin k) ℝ) (hr : 0<noiseDimension W (noFixed N)) :
    (∫ z, radial W z^2 ∂(standardNormalLaw (Fin N)))=1 := by
  let r := noiseDimension W (noFixed N)
  let f := fun z ↦ (noiseBasis W (noFixed N)).transpose *ᵥ z
  have law : HasLaw f (standardNormalLaw (Fin r)) (standardNormalLaw (Fin N)) :=
    orthonormal_coordinates_law id measurable_id HasLaw.id _ (noise_basis_orthonormal W (noFixed N))
  simp_rw [radial_sq,noise_energy_coordinates]
  rw [integral_div]
  have hm : Measurable (fun x : Fin r → ℝ ↦ sqNorm x) := by unfold sqNorm; fun_prop
  have h := law.integral_comp hm.aestronglyMeasurable
  change (∫ z, sqNorm (f z) ∂(standardNormalLaw (Fin N))) / (r:ℝ)=1
  simp only [Function.comp_apply] at h
  rw [h]
  have mean := normal_energy_mean (fun i (z : Fin r → ℝ) ↦ z i) standard_normal_coordinate_law
  rw [show (∫ z, sqNorm z ∂(standardNormalLaw (Fin r)))=(r:ℝ) by simpa [sqNorm] using mean,
    div_self (Nat.cast_ne_zero.mpr hr.ne')]

theorem transfer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Matrix (Fin N) (Fin k) ℝ) (hr : 0<noiseDimension W (noFixed N))
    (L : (Fin N → ℝ) →L[ℝ] E) :
    (∫ z, ‖L (Real.sqrt (noiseDimension W (noFixed N) : ℝ) • direction W z)‖^2 ∂(standardNormalLaw (Fin N))) =
      ∫ z, ‖L (noiseProjection W (noFixed N) *ᵥ z)‖^2 ∂(standardNormalLaw (Fin N)) := by
  let s := Real.sqrt (noiseDimension W (noFixed N) : ℝ)
  let P := standardNormalLaw (Fin N)
  let g := fun u : Fin N → ℝ ↦ ‖L (s • u)‖^2
  have mg : Measurable g := ((L.continuous.comp (continuous_const_smul s)).norm.pow 2).measurable
  have ind : IndepFun (radial W) (direction W) P := by
    apply (indepFun_iff_map_prod_eq_prod_map_map (radial_measurable W).aemeasurable (direction_measurable W).aemeasurable).mpr
    rw [secondary_polar_law W hr,direction_law W hr]; rfl
  have eq (z) : ‖L (noiseProjection W (noFixed N) *ᵥ z)‖^2 =
      (radial W z)^2 * g (direction W z) := by
    rw [secondary_marks_eq W hr,mul_smul,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (radial_nonneg W z),mul_pow]
  simp_rw [eq]
  have H := (ind.comp (measurable_id.pow_const 2) mg).integral_fun_mul_eq_mul_integral
    ((radial_measurable W).pow_const 2).aestronglyMeasurable (mg.comp (direction_measurable W)).aestronglyMeasurable
  change _ = ∫ z, (radial W z)^2 * g (direction W z) ∂P
  simp only [Function.comp_apply,id_eq] at H
  dsimp only [P] at H ⊢
  rw [H,radial_second W hr,one_mul]

variable (w : J × T → Fin N → ℝ) (hw : ∀ t i, 0≤w t i ∧ w t i≤1)
noncomputable def paths : (Fin N → ℝ) →L[ℝ] BoundedPath (J × T) :=
  let col (i : Fin N) : BoundedPath (J × T) := ⟨fun t ↦ w t i,memℓp_infty ⟨1,by
    rintro _ ⟨t,rfl⟩; simpa only [Real.norm_eq_abs,abs_of_nonneg (hw t i).1] using (hw t i).2⟩⟩
  (Real.sqrt N)⁻¹ • ∑ i : Fin N, (ContinuousLinearMap.proj (R:=ℝ) i).smulRight (col i)

theorem eval (x : Fin N → ℝ) (t : J × T) : paths w hw x t = (Real.sqrt N)⁻¹*(w t ⬝ᵥ x) := by
  simp only [paths,_root_.smul_apply,_root_.sum_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply,lp.coeFn_smul,
    lp.coeFn_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,dotProduct]
  congr 1; apply sum_congr rfl; intro i _; exact mul_comm _ _

theorem vector_moment (W : Matrix (Fin N) (Fin k) ℝ)
    (order : J → Fin N ≃ Fin N) (sorted : ∀ j t, Antitone (w (j,t) ∘ order j)) :
    (∫ z, ‖paths w hw (noiseProjection W (noFixed N) *ᵥ z)‖^2 ∂(standardNormalLaw (Fin N))) ≤
      2*Fintype.card J := by
  let R := noiseProjection W (noFixed N)
  let P := standardNormalLaw (Fin N)
  let A := fun j (z : Fin N → ℝ) ↦ peak (cut (order j)) (R *ᵥ z)
  let sc := (Real.sqrt N)⁻¹
  have integ j : Integrable (fun z ↦ (A j z)^2) P := by
    have e : A j = peak (fun k ↦ R *ᵥ cut (order j) k) := by
      funext z; simp only [A,peak,dotProduct_mulVec,← mulVec_transpose,
        show R.transpose=R from residual_matrix_symmetric _]
    rw [e]; exact integrable_peak _
  have scsq : sc^2=(N:ℝ)⁻¹ := by simp [sc,inv_pow,Real.sq_sqrt]
  have point z : ‖paths w hw (R *ᵥ z)‖ ≤ Real.sqrt (sc^2*(∑ j, (A j z)^2)) := by
    apply lp.norm_le_of_forall_le (Real.sqrt_nonneg _)
    rintro ⟨j,t⟩
    rw [Real.norm_eq_abs,eval,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt N)⁻¹)]
    have h := OrderedWeights.dominated (order j) (w (j,t)) (R *ᵥ z) (hw _) (sorted j t)
    simp only [← cut_prefix] at h
    change _ ≤ A j z at h
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ sc by positivity)
    apply hh.trans
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]; gcongr
    exact single_le_sum (fun l _ ↦ sq_nonneg (A l z)) (mem_univ j)
  have major z := (pow_le_pow_left₀ (norm_nonneg _) (point z) 2).trans_eq
    (Real.sq_sqrt (mul_nonneg (sq_nonneg sc) (sum_nonneg (fun _ _ ↦ sq_nonneg _))))
  apply (integral_mono_of_nonneg (ae_of_all P (fun _ ↦ sq_nonneg _))
    ((integrable_finsetSum univ (fun j _ ↦ integ j)).const_mul (sc^2)) (ae_of_all P major)).trans
  rw [integral_const_mul,integral_finsetSum _ (fun j _ ↦ integ j),scsq]
  have le := sum_le_sum (s:=univ) (fun j _ ↦ gaussian_max (order j) W)
  change (∑ j, ∫ z, A j z ^ 2 ∂P) ≤ _ at le
  simp only [sum_const,card_univ,nsmul_eq_mul] at le
  calc _ ≤ (N:ℝ)⁻¹*((Fintype.card J:ℝ)*(2*N)) := mul_le_mul_of_nonneg_left le (by positivity)
       _ ≤ _ := by
         by_cases e : N=0
         · simp [e]
         · apply le_of_eq; field_simp

theorem mean_rotation (W : Matrix (Fin N) (Fin k) ℝ) (hr : 0<noiseDimension W (noFixed N))
    (order : J → Fin N ≃ Fin N) (sorted : ∀ j t, Antitone (w (j,t) ∘ order j))
    : (∫ z, ‖paths w hw (Real.sqrt (noiseDimension W (noFixed N):ℝ) • direction W z)‖
        ∂(standardNormalLaw (Fin N))) ≤ Real.sqrt (2*Fintype.card J) := by
  let s := Real.sqrt (noiseDimension W (noFixed N):ℝ)
  let X := fun z ↦ ‖paths w hw (s • direction W z)‖
  have hm : Measurable X := ((paths w hw).continuous.comp (continuous_const_smul s)).norm.measurable.comp
    (direction_measurable W)
  have hX : MemLp X 2 (standardNormalLaw (Fin N)) := by
    apply MemLp.of_bound hm.aestronglyMeasurable (‖paths w hw‖*s)
    apply ae_of_all; intro z; rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    apply ((paths w hw).le_opNorm _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.sqrt_nonneg _) (direction_norm_le W z)) (norm_nonneg _)
  have moment := (transfer W hr (paths w hw)).le.trans (vector_moment w hw W order sorted)
  have m := ScoreEnvelope.abs_mean_of_energy hX (Real.sqrt_nonneg (2*(Fintype.card J:ℝ))) (by
    rw [Real.sq_sqrt (by positivity)]; exact moment)
  simp only [X,abs_of_nonneg (norm_nonneg _)] at m
  exact m

/-- Proposition 7(ii), for all thresholds, including indicator columns.
The reflection argument gives the stronger constant 4 inside the square root. -/
theorem comparison (W : Matrix (Fin N) (Fin k) ℝ) (hr : 0<noiseDimension W (noFixed N))
    (order : J → Fin N ≃ Fin N) (sorted : ∀ j t, Antitone (w (j,t) ∘ order j))
    (h : BoundedPath (J × T) → ℝ) (hb : ∀ x, |h x| ≤ 1) (hl : LipschitzWith 1 h) :
    |(∫ z, h (paths w hw (Real.sqrt (noiseDimension W (noFixed N):ℝ) • direction W z))
       ∂(standardNormalLaw (Fin N))) -
     ∫ z, h (paths w hw (noiseProjection W (noFixed N) *ᵥ z)) ∂(standardNormalLaw (Fin N))| ≤
       Real.sqrt (4*Fintype.card J/(noiseDimension W (noFixed N):ℝ)) := by
  have m := mean_rotation w hw W hr order sorted
  apply (bl_rate_two W hr (paths w hw) h hb hl).trans
  apply (mul_le_mul_of_nonneg_left m (Real.sqrt_nonneg _)).trans_eq
  rw [← Real.sqrt_mul (by positivity)]; congr 1; ring

/-- Expected supremum-norm distance in the common-direction coupling for
an arbitrary positive fitted scale. The scalar d is the ratio of the
residual standard deviation to that scale, conditional on the summaries. -/
theorem general_scale (W : Matrix (Fin N) (Fin k) ℝ) (hr : 0<noiseDimension W (noFixed N))
    (order : J → Fin N ≃ Fin N) (sorted : ∀ j t, Antitone (w (j,t) ∘ order j)) (d : ℝ) :
    (∫ z, ‖d • paths w hw (Real.sqrt (noiseDimension W (noFixed N):ℝ) • direction W z)
      - paths w hw (noiseProjection W (noFixed N) *ᵥ z)‖ ∂(standardNormalLaw (Fin N))) ≤
    (|d-1|+Real.sqrt (2/(noiseDimension W (noFixed N):ℝ)))*Real.sqrt (2*Fintype.card J) := by
  let r := noiseDimension W (noFixed N)
  let P := standardNormalLaw (Fin N)
  let s := Real.sqrt (r:ℝ)
  let Y := fun v : Fin N → ℝ ↦ ‖paths w hw (s • v)‖
  have mY : Measurable Y := ((paths w hw).continuous.comp (continuous_const_smul s)).norm.measurable
  have ind : IndepFun (radial W) (direction W) P := by
    apply (indepFun_iff_map_prod_eq_prod_map_map (radial_measurable W).aemeasurable (direction_measurable W).aemeasurable).mpr
    rw [secondary_polar_law W hr,direction_law W hr]; rfl
  have scalar : Measurable (fun t : ℝ ↦ |d-t|) := by fun_prop
  have prod := (ind.comp scalar mY).integral_fun_mul_eq_mul_integral
    (scalar.comp (radial_measurable W)).aestronglyMeasurable (mY.comp (direction_measurable W)).aestronglyMeasurable
  simp only [Function.comp_apply] at prod
  have path z : ‖d • paths w hw (s • direction W z) - paths w hw (noiseProjection W (noFixed N) *ᵥ z)‖ =
      |d-radial W z| * Y (direction W z) := by
    rw [secondary_marks_eq W hr,mul_smul]
    rw [map_smul (paths w hw) (radial W z)]
    change ‖d • paths w hw (s • direction W z)-radial W z • paths w hw (s • direction W z)‖=_
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  have hd z : |d-radial W z| ≤ |d-1| + |radial W z-1| := by
    simpa only [Real.dist_eq,abs_sub_comm (1:ℝ) (radial W z)] using dist_triangle d 1 (radial W z)
  have lp : MemLp (fun z ↦ radial W z^2-1) 2 P := by
    simpa only [radial_sq] using (energy_memLp_and_moment W hr).1
  have hi : Integrable (fun z ↦ |radial W z-1|) P := by
    apply (lp.integrable one_le_two).abs.mono'
      ((radial_measurable W).sub_const 1).abs.aestronglyMeasurable
    refine ae_of_all _ (fun z ↦ ?_)
    rw [Real.norm_eq_abs,abs_abs,show radial W z^2-1=(radial W z-1)*(radial W z+1) by ring,abs_mul,
      abs_of_nonneg (by linarith [radial_nonneg W z] : 0 ≤ radial W z+1)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [radial_nonneg W z])
  have hlen : (∫ z, |d-radial W z| ∂P) ≤ |d-1|+Real.sqrt (2/(r:ℝ)) := by
    apply (integral_mono_of_nonneg (ae_of_all _ (fun _ ↦ abs_nonneg _))
      ((integrable_const |d-1|).add hi) (ae_of_all _ hd)).trans
    change (∫ z, |d-1| + |radial W z-1| ∂P) ≤ _
    rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
    exact add_le_add le_rfl (by simpa only [normalSquareVariance_eq_two] using radial_mean_abs_le W hr)
  change (∫ z, ‖d • paths w hw (s • direction W z)-paths w hw (noiseProjection W (noFixed N) *ᵥ z)‖ ∂P) ≤ _
  simp_rw [path]; rw [prod]
  exact mul_le_mul hlen (mean_rotation w hw W hr order sorted) (integral_nonneg (fun _ ↦ norm_nonneg _)) (by positivity)

/-- The bound as printed for the conditional path laws, with each column's
ordering and scale held at the value determined by the fitting summaries. -/
theorem printed_bound [MeasurableSpace (BoundedPath (J × T))] [BorelSpace (BoundedPath (J × T))]
    (W : Matrix (Fin N) (Fin k) ℝ) (hr : 0<noiseDimension W (noFixed N))
    (u : J → Fin N → ℝ) (mono : ∀ j t i l, u j i ≤ u j l → w (j,t) l ≤ w (j,t) i) :
    blDistance ((standardNormalLaw (Fin N)).map (fun z ↦ paths w hw
      (Real.sqrt (noiseDimension W (noFixed N):ℝ) • direction W z)))
      ((standardNormalLaw (Fin N)).map (fun z ↦ paths w hw (noiseProjection W (noFixed N) *ᵥ z))) ≤
      Real.sqrt (24*Fintype.card J/(noiseDimension W (noFixed N):ℝ)) := by
  let ord j := Tuple.sort (u j)
  have sorted j t : Antitone (w (j,t) ∘ ord j) :=
    fun i l hil ↦ mono j t _ _ (Tuple.monotone_sort (u j) hil)
  have m₁ : Measurable (fun z ↦ paths w hw (Real.sqrt (noiseDimension W (noFixed N):ℝ) • direction W z)) := ((paths w hw).continuous.comp (continuous_const_smul (Real.sqrt (noiseDimension W (noFixed N):ℝ)))).measurable.comp (direction_measurable W)
  have m₂ : Measurable (fun z ↦ paths w hw (noiseProjection W (noFixed N) *ᵥ z)) := (paths w hw).continuous.measurable.comp (noiseProjection W (noFixed N)).mulVecLin.toContinuousLinearMap.continuous.measurable
  have := RadialGeneral.blClass_nonempty (E:=BoundedPath (J × T))
  apply ciSup_le; intro f
  rw [integral_map m₁.aemeasurable f.2.1.continuous.measurable.aestronglyMeasurable,
      integral_map m₂.aemeasurable f.2.1.continuous.measurable.aestronglyMeasurable]
  apply (comparison w hw W hr ord sorted f.1 f.2.2 f.2.1).trans
  apply Real.sqrt_le_sqrt
  gcongr; norm_num

end P0.OrderedGaussianBound
