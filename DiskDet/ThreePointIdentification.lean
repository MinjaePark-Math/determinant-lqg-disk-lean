import DiskDet.InsertionIdentity
import DiskDet.MarkedRadialTranslation
import DiskDet.MarkedRadialLaw

/-! # The same field and perimeter in the two three-point constructions

The radial ensembles agree before the deterministic conversion to
semicircle length. Keeping that conversion explicit is essential for the
constant part of the field.
-/
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Change Sobolev.Chart.Barrier
open TripleAction (sub_inserted sub_tilt sub_unit sub_unit_eq markedMass)
open TripleAction.Palm (unitEnsemble rawUnit)
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
variable {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2)

theorem same_sample :
    ThreePoint.sample ha =ᵐ[ThreePoint.source ha] rawUnit ha.1 ha.2 := by
  have hs := sub_unit_eq ha.1 ha.2
  rw [← source_eq ha] at hs
  filter_upwards [ThreePoint.exact_sample ha, hs, (ThreePoint.source_ac ha).ae_le (mass_eq ha),
    (ThreePoint.source_ac ha).ae_le (inserted_eq ha)] with x hx hu hm hi
  refine Prod.ext ?_ ?_
  · rw [hx.1,hm,rawUnit,TripleAction.Palm.shift,one_div,Real.log_inv,mul_neg,neg_smul]
    abel_nf
  · apply (show Function.Injective ThreePoint.underlying from fun _ _ h => Subtype.ext h)
    rw [hx.2,hi]
    change (unit (sub_inserted ha.1 ha.2 x)).map Shift.rim =
      (sub_unit ha.1 ha.2 x).toMeasure.map Shift.rim
    rw [hu]
    rfl

theorem same_ensemble : ThreePoint.ensemble ha = unitEnsemble ha.1 ha.2 := by
  apply ProbabilityMeasure.toMeasure_injective
  change (ThreePoint.source ha).map (ThreePoint.sample ha) =
    (sub_tilt ha.1 ha.2).map (rawUnit ha.1 ha.2)
  rw [Measure.map_congr (same_sample ha),source_eq]

/-- The factor relating raw lengths translates the harmonic field but
leaves the unit perimeter measure unchanged. -/
theorem semicircle_ensemble :
    lengthEnsemble ha = (unitEnsemble ha.1 ha.2).map (adjust_meas a).aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [lengthEnsemble,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,same_ensemble]

def translateField (a : ℝ) (z : DiskPair) : DiskPair :=
  (z.1 - (1 / ModeChange.boundaryCharge a) • ((2/a * Real.log (lengthFactor a)) • oneImage),z.2)

theorem translate_meas (a : ℝ) : Measurable (translateField a) :=
  (measurable_fst.sub measurable_const).prodMk measurable_snd

/-- Equality of the joint disk laws, including the deterministic shift
in Weyl coordinates, at every perimeter and every bulk parameter. -/
theorem disk_translation (A : SmoothBasis) (p : ℝ) (L : ℝ≥0) :
    (qDisk A (lengthEnsemble ha) p a L).toMeasure =
      (qDisk A (unitEnsemble ha.1 ha.2) p a L).toMeasure.map (translateField a) := by
  let μ := (unitEnsemble ha.1 ha.2).toMeasure
  let G := (gaussianLaw A.e).toMeasure
  let f := background a L ∘ adjust a
  have hf := (background_continuous a L).measurable.comp (adjust_meas a)
  have h := Measure.map_prod_map μ G hf measurable_id
  have k := Measure.map_prod_map μ G (background_continuous a L).measurable measurable_id
  rw [Measure.map_id] at h k
  simp only [semicircle_ensemble,qDisk,jointLaw,scaled,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod]
  rw [Measure.map_map (background_continuous a L).measurable (adjust_meas a),h,k,
    Measure.map_map (continuous_addGaussian p).measurable (hf.prodMap measurable_id),
    Measure.map_map (continuous_addGaussian p).measurable
      ((background_continuous a L).measurable.prodMap measurable_id),
    Measure.map_map (translate_meas a) ((continuous_addGaussian p).measurable.comp
      ((background_continuous a L).measurable.prodMap measurable_id))]
  congr 1
  funext z
  refine Prod.ext ?_ rfl
  simp only [Function.comp_apply,Prod.map,background,adjust,addGaussian,translateField,
    id_eq,smul_add,smul_sub]
  abel_nf

end DiskDet.Semicircle
