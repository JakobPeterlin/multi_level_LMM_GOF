import Paper0.TildeRepresentation
import ResidualProcesses.FiniteRankCalibration

/-! The joint law of the fitting summaries and the primary and secondary
directions used by rotations. Conditional on the summaries, any measurable
statistic table has the finite-sample rank bounds, including with tied rows. -/
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
namespace P0.ExactRotationRanks
open ResidualProcesses ProjectedLikelihood LikelihoodSummaries GaussianSubspaces RandomLMMKernels
  TildeRepresentation TildeCalibration DataDrivenRanks FiniteRankCalibration
variable {N k B : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem cons_law {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun z : A × (Fin B → A) ↦ Fin.cons z.1 z.2)
      (ν.prod (Measure.pi fun _ : Fin B ↦ ν)) (Measure.pi fun _ : Fin (B+1) ↦ ν) := by
  simpa [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']
    using (measurePreserving_piFinSuccAbove (fun _ : Fin (B+1) ↦ ν) 0).symm

theorem ensemble (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Matrix (Fin N) (Fin k) ℝ) (hr : 0<noiseDimension W (noFixed N))
    (σ : ℝ) (hs : 0<σ) (b : Ω → Fin k → ℝ) (e : Ω → Fin N → ℝ)
    (mb : Measurable b) (me : Measurable e) (law : HasLaw e (standardNormalLaw (Fin N)) P)
    (ind : IndepFun b e P) (B : ℕ) :
    let y := fun x ↦ W *ᵥ b x + σ • e x
    let q := fun x ↦ summary W (noFixed N) (y x)
    (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin N)))).map
      (fun z ↦ (q z.1, Fin.cons (direction W (y z.1)) (fun j ↦ direction W (z.2 j)))) =
      (P.map q).prod (Measure.pi (fun _ : Fin (B+1) ↦ sphereLaw W)) := by
  intro y q
  have : Nonempty (Fin (noiseDimension W (noFixed N))) := ⟨⟨0,hr⟩⟩
  have my : Measurable y := by dsimp [y]; fun_prop
  have mq : Measurable q := (summary_measurable _ _).comp my
  have : IsProbabilityMeasure (P.map q) := (Measure.isProbabilityMeasure_map_iff mq.aemeasurable).mpr inferInstance
  have prim : MeasurePreserving (fun x ↦ (q x,direction W (y x))) P ((P.map q).prod (sphereLaw W)) :=
    ⟨mq.prodMk ((direction_measurable W).comp my),primary_direction_law P W hr σ hs b e mb me law ind⟩
  have draw : MeasurePreserving (direction W) (standardNormalLaw (Fin N)) (sphereLaw W) :=
    ⟨direction_measurable W,direction_law W hr⟩
  have allDraw := measurePreserving_pi (fun _ : Fin B ↦ standardNormalLaw (Fin N)) (fun _ ↦ sphereLaw W) (fun _ ↦ draw)
  have split := measurePreserving_prodAssoc (P.map q) (sphereLaw W) (Measure.pi (fun _ : Fin B ↦ sphereLaw W))
  exact (((MeasurePreserving.id (P.map q)).prod (cons_law (B:=B) (sphereLaw W))).comp
    (split.comp (prim.prod allDraw))).map_eq

/-- Multiplying every direction by the common residual radius gives the
actual marks. The statistic can compute every column of the table from them. -/
theorem rank_bounds {J : Type*} [Fintype J] [Nonempty J]
    (W : Matrix (Fin N) (Fin k) ℝ) (hr : 0<noiseDimension W (noFixed N))
    (stat : (Fin N → ℝ) → J → ℝ) (ms : Measurable stat) (c : ℝ)
    (B k₀ : ℕ) (hk : k₀≤B+1) :
    let row := fun u : Fin N → ℝ ↦ stat (c • u)
    let p := (Measure.pi (fun _ : Fin (B+1) ↦ sphereLaw W))
      {z | rank (scaleScore (fun i ↦ row (z i))) 0 ≤ k₀}
    (B+1:ℝ≥0∞)*p ≤ k₀ ∧
      ((∀ j, NullSingletonClass ((sphereLaw W).map (fun u ↦ row u j))) →
        (k₀:ℝ≥0∞)+1 ≤ (B+1:ℝ≥0∞)*p+Fintype.card J) := by
  intro row p
  have : Nonempty (Fin (noiseDimension W (noFixed N))) := ⟨⟨0,hr⟩⟩
  have mr : Measurable row := ms.comp (continuous_const_smul c).measurable
  have hk' : k₀≤Fintype.card (Fin (B+1)) := by simpa using hk
  constructor
  · simpa [p] using iid_scale_rank_conservative (sphereLaw W) row mr (0 : Fin (B+1)) k₀ hk'
  · intro atom
    simpa [p] using (iid_scale_rank_bounds (sphereLaw W) row mr atom (0 : Fin (B+1)) k₀ hk').1

end P0.ExactRotationRanks
