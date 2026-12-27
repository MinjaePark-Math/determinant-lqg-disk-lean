import DiskDet.ThreePointIdentification
import DiskDet.ThreePointWeight
import DiskDet.PalmRestoredLaw

/-! # Centering and the deterministic convention for boundary length -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Change ThreePoint
open TripleAction.Palm (unitEnsemble)
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 900000

/-- The recovered constant changes exactly by the added scalar. No almost
sure restriction on the field or convergence of its series is needed. -/
theorem constant_sub (A : SmoothBasis) (W : H0) (t : ℝ) :
    (coordinates A (W - t • oneImage)).2 = (coordinates A W).2 - t := by
  let P := probes A.e A.ortho
  have he : FixedBoundary.coefficients P.bulk (W - t • oneImage) =
      FixedBoundary.coefficients P.bulk W := by
    funext i
    simp only [FixedBoundary.coefficients,map_sub,map_smul,P.bulk_c,smul_zero,sub_zero]
  change (TwoCharge.decode P (W - t • oneImage)).2 = (TwoCharge.decode P W).2 - t
  simp only [TwoCharge.decode, he, map_sub, map_smul, P.constant_c,smul_eq_mul,mul_one]
  ring

theorem center_translate (A : SmoothBasis) (a : ℝ) :
    centerField A ∘ translateField a = centerField A := by
  funext z
  simp only [Function.comp_apply,centerField,translateField,smul_smul,constant_sub,sub_smul]
  abel

variable {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2) (A : SmoothBasis)

theorem centered_ensemble (p : ℝ) (L : ℝ≥0) :
    (qDisk A (lengthEnsemble ha) p a L).toMeasure.map (centerField A) =
    (qDisk A (unitEnsemble ha.1 ha.2) p a L).toMeasure.map (centerField A) := by
  rw [disk_translation ha,Measure.map_map (measurable_centerField A) (translate_meas a),
    center_translate]

/-- Every normalized change of measure depending only on the centered
field, including the mark and perimeter corrections, commutes with the
change of raw length convention. -/
theorem centered_tilt (p : ℝ) (L : ℝ≥0) {D : H0 → ℝ≥0∞} (hD : Measurable D) :
    let μ := (qDisk A (lengthEnsemble ha) p a L).toMeasure
    let ν := (qDisk A (unitEnsemble ha.1 ha.2) p a L).toMeasure
    (μ.withDensity (DiskDet.Boundary.normalize μ (D ∘ centerField A))).map (centerField A) =
    (ν.withDensity (DiskDet.Boundary.normalize ν (D ∘ centerField A))).map (centerField A) := by
  dsimp only
  rw [map_normalized _ (measurable_centerField A) hD,
    map_normalized _ (measurable_centerField A) hD,centered_ensemble]

end DiskDet.Semicircle
