import DiskDet.StripMovingTargetLaw

/-! Matching the bias-weighted tests and comparing the two three-point representatives. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge CriticalLength
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open scoped BoundedContinuousFunction
namespace Radius
variable {W : Type*} [MeasurableSpace W]

namespace Fixed
open Semicircle Real DiameterGreen DiameterGreen.Grid DiameterGreen.Sampling
variable (A : SmoothBasis) {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

open FullField

namespace Reconstruct

namespace Moving

open HarmonicMass
local notation "Pstd" => Loops.coordinateLaw 1
variable (c : Sobolev.Chart)

open Metric
local notation "U" => UniformEmbedding.Boundary
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable (ha : a ∈ Ioo (0:ℝ) 2)
local notation "V" => (ℕ → ℝ)
local notation "Record" => ((ℕ → ℝ) × Measure U)
open RadialPairMoment

local notation "Cht" => NearCritical.Chart
open Rechart

theorem target_mean {F : Cht → ℝ≥0∞} (hf : Measurable F) :
    TargetMean ha (scale a) (testBulk A a (viewUnit a (resample a target F)))
      (insertionMass ha * ∫⁻ z, resample a target F z ∂(targetLaw A ha).toMeasure) := by
  have hh := resample_meas a target hf
  rw [insertionMass,mul_assoc,target_integral A ha hh]
  have hg : ∀ᵐ p ∂Palm.source (Palm.charge a), Good ha p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (good ha)
  filter_upwards [support_carried ha] with u hu
  let g := ordered left right u
  refine Eq.trans ?_ (target_band ha g (scale_good ha.2).1 (scale_good ha.2).2
    (targetTest_meas A ha hh))
  apply lintegral_congr_ae
  filter_upwards [hg,hu] with p hp hv
  exact congrArg (_ * ·) (target_invariant A ha g hp hv hf)

theorem same_chart :
    representative target (weyl_meas target) a (fullDisk A ha) =
      representative target (weyl_meas target) a (targetLaw A ha) :=
  compare_fresh A ha _ fun _ hf => target_mean A ha hf

open Palm.MarkLimit.Block

theorem target_fixed :
    representative target (weyl_meas target) a (targetLaw A ha) = targetLaw A ha := by
  have ho : a ∈ Ioc (0:ℝ) 2 := ⟨ha.1,ha.2.le⟩
  have he := family_resampling A ho
  simp only [unitFamily,dif_pos ha.2] at he
  rw [targetLaw,ExtraField.representative_noise target A ha.1,rechart_shift target ha.1,he]

theorem marked_identification :
    representative target (weyl_meas target) a (fullDisk A ha) =
      combined A localCode (centered a (calibration a) (Palm.radialChart ha.1 ha.2)) := by
  rw [same_chart A ha,target_fixed A ha,targetLaw,ExtraField.noise_unit]

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
