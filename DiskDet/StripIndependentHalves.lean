import DiskDet.StripDiskCorrection

/-! Specifying the radial law by two independent equally distributed halves. -/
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

namespace Original

open FunctionField HarmonicMass

open Direction Grid.Contest

structure TwoHalves (P : ProbabilityMeasure Motion) : Prop where
  indep : IndepFun plus minus P.toMeasure
  equal : P.toMeasure.map plus = P.toMeasure.map minus

theorem two_unique {P : ProbabilityMeasure Motion} (hp : TwoHalves P)
    (he : P.toMeasure.map plus = (normLaw A a).map plus) :
    P.toMeasure = normLaw A a := by
  apply Function.LeftInverse.injective (show Function.LeftInverse (Measure.comap splitPath)
    (Measure.map splitPath) from fun μ => split_embed.comap_map μ)
  unfold splitPath
  rw [(indepFun_iff_map_prod_eq_prod_map_map plus_meas.aemeasurable minus_meas.aemeasurable).mp hp.indep,
    (indepFun_iff_map_prod_eq_prod_map_map plus_meas.aemeasurable minus_meas.aemeasurable).mp
      (norm_independent A a),← hp.equal,← norm_symmetric,he]

structure Conditioned (ha : a ∈ Ioo (0:ℝ) 2) (P : ProbabilityMeasure Motion) : Prop
    extends TwoHalves P where
  limit : Tendsto (conditioned A ha) atTop (𝓝 (P.map plus_meas.aemeasurable))

theorem centered_conditioned (ha : a ∈ Ioo (0:ℝ) 2) :
    Conditioned A ha (centeredLaw A ha) :=
  ⟨⟨centered_independent A ha,peak_symmetric A ha⟩,conditioned_limit A ha⟩

theorem conditioned_unique (ha : a ∈ Ioo (0:ℝ) 2) {P : ProbabilityMeasure Motion}
    (hp : Conditioned A ha P) : P.toMeasure = normLaw A a := by
  apply two_unique A hp.toTwoHalves
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hp.limit
    (Crossing.Transfer.Moments.Shape.meander_limit A ha))

def besselPath (w : Trajectory) : Motion where
  toFun t := - size (w t)
  continuous_toFun := by unfold size; fun_prop

theorem bessel_eq : besselPath = normPath (drift 2) := by
  funext w
  apply ContinuousMap.ext
  intro t
  simp [besselPath,normPath,radialValue,translate,drift_zero]

theorem bessel_meas : Measurable besselPath := bessel_eq.symm ▸ norm_meas (drift 2)

def bessel : ProbabilityMeasure Motion :=
  ⟨(driver A).map besselPath,Measure.isProbabilityMeasure_map bessel_meas.aemeasurable⟩

theorem bessel_law : (bessel A).toMeasure = normLaw A 2 := by
  rw [bessel,ProbabilityMeasure.coe_mk,bessel_eq]
  rfl

theorem bessel_halves : TwoHalves (bessel A) := by
  constructor
  · rw [bessel_law]
    exact norm_independent A 2
  rw [bessel_law]
  exact norm_symmetric A 2

end Original
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
