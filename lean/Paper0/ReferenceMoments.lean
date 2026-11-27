import Paper0.ProfileValidity

/-! Finite identities for the centred ordering and moment bounds for fresh
or observed-unit reference draws. All expectations can use the reference
law with the observed data held fixed. -/
open MeasureTheory Finset
open scoped BigOperators
namespace P0.ReferenceMoments

/-- Simultaneously shifting an ordering and its thresholds preserves the
whole weight matrix, for every kernel including a discontinuous one. -/
theorem shifted_weights {I T : Type*} (weight : ℝ → ℝ) (u : I → ℝ)
    (t : T → ℝ) (a : ℝ) (i : I) (j : T) :
    weight ((a + u i) - (a + t j)) = weight (u i - t j) := by
  congr 1
  ring

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
  {P : Measure Ω}

/-- For centred uncorrelated coordinates of unit variance, the squared
coefficient norm is the second moment of the reference contrast. -/
theorem isotropic_contrast [DecidableEq J] [IsProbabilityMeasure P] (X : Ω → J → ℝ)
    (h2 : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (mom : ∀ i j, (∫ ω, X ω i * X ω j ∂P) = if i = j then 1 else 0)
    (w : J → ℝ) :
    (∫ ω, ProfileValidity.contrast w (X ω)^2 ∂P) = ∑ i, (w i)^2 := by
  rw [ProfileValidity.second_contrast X h2 w]
  classical
  apply sum_congr rfl
  intro i _
  simp [mom, mul_ite, ite_mul, sq]

/-- With one multiplier per unit, the largest unit score energy controls
the second moment of every contrast. The sets of observations may have
different sizes. -/
theorem unit_contrast [DecidableEq J] [IsProbabilityMeasure P]
    {I : J → Type*} [∀ j, Fintype (I j)]
    (X : Ω → J → ℝ) (h2 : ∀ j, MemLp (fun ω ↦ X ω j) 2 P)
    (mom : ∀ i j, (∫ ω, X ω i * X ω j ∂P) = if i = j then 1 else 0)
    (a g : (j : J) → I j → ℝ) (D : ℝ) (bound : ∀ j, ∑ i, (g j i)^2 ≤ D) :
    (∫ ω, ProfileValidity.contrast (fun j ↦ ∑ i, a j i * g j i) (X ω)^2 ∂P) ≤
      (∑ j, ∑ i, (a j i)^2) * D := by
  rw [isotropic_contrast X h2 mom, sum_mul]
  apply sum_le_sum
  intro j _
  exact (sum_mul_sq_le_sq_mul_sq univ (a j) (g j)).trans
    (mul_le_mul_of_nonneg_left (bound j) (sum_nonneg (fun i _ ↦ sq_nonneg (a j i))))

/-- A uniform pointwise second-moment bound also bounds the expected
squared root CvM for any probability weights on a finite fitted grid. -/
theorem grid_energy (G : J → Ω → ℝ) (weight : J → ℝ)
    (hw : ∀ j, 0 ≤ weight j) (mass : ∑ j, weight j = 1)
    (h2 : ∀ j, Integrable (fun ω ↦ G j ω ^ 2) P) (D : ℝ)
    (bound : ∀ j, (∫ ω, G j ω ^ 2 ∂P) ≤ D) :
    (∫ ω, ∑ j, weight j * G j ω ^ 2 ∂P) ≤ D := by
  rw [integral_finsetSum _ (fun j _ ↦ (h2 j).const_mul _)]
  simp_rw [integral_const_mul]
  calc ∑ j, weight j * (∫ ω, G j ω ^ 2 ∂P) ≤ ∑ j, weight j * D :=
         sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (bound j) (hw j))
       _ = D := by rw [← sum_mul, mass, one_mul]

end P0.ReferenceMoments
