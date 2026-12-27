import DiskDet.StripPeakAll

/-! The probability law of the centered trajectory and its exact horizontal and vertical mixture. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)

open FullField TripleAction
local notation "Ω" => FreeSample

variable {a : ℝ}

def centeredMeasure (ha : a ∈ Ioo (0:ℝ) 2) :=
  (freeSource.withDensity (peakWeight A ha)).map (centeredPath A ha)

theorem centered_mass (ha : a ∈ Ioo (0:ℝ) 2) :
    centeredMeasure A ha univ = peakMass A ha := by
  rw [centeredMeasure,Measure.map_apply (centered_meas A ha) MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  rfl

def centeredLaw (ha : a ∈ Ioo (0:ℝ) 2) : ProbabilityMeasure Motion :=
  ⟨(peakMass A ha)⁻¹ • centeredMeasure A ha,by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,centered_mass,
      ENNReal.inv_mul_cancel (peakMass_ne A ha) (peakMass_finite_all A ha)]⟩

theorem centered_scale (ha : a ∈ Ioo (0:ℝ) 2) :
    peakMass A ha • (centeredLaw A ha).toMeasure = centeredMeasure A ha := by
  change peakMass A ha • ((peakMass A ha)⁻¹ • centeredMeasure A ha) = _
  rw [smul_smul,ENNReal.mul_inv_cancel (peakMass_ne A ha) (peakMass_finite_all A ha),one_smul]

theorem radial_decomposition (ha : a ∈ Ioo (0:ℝ) 2)
    {F : Motion → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ f, F f ∂radialMeasure A (drift a)) =
      peakMass A ha * ∫⁻ g, ∫⁻ c, ∫⁻ b : ℝ, F (along b (raisePath g c))
        ∂volume ∂constantMeasure (drift a) ∂(centeredLaw A ha).toMeasure := by
  change _ = peakMass A ha * ∫⁻ g, allShifts (drift a) F g ∂(centeredLaw A ha).toMeasure
  rw [← smul_eq_mul,← lintegral_smul_measure,centered_scale,centeredMeasure,
    lintegral_map (allShifts_meas _ hf) (centered_meas A ha),radial_palm A ha hf]
  exact (lintegral_withDensity_eq_lintegral_mul _ (peakWeight_meas A ha)
    ((allShifts_meas _ hf).comp (centered_meas A ha))).symm

end DiskDet.DiameterGreen.Grid
