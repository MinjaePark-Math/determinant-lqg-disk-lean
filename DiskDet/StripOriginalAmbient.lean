import DiskDet.StripDiskNormalization

/-! Joint weak convergence with the boundary coordinate in the space of finite measures. -/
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

def ambient (z : NearCritical.Chart) : Pair := (z.1,Rechart.lengthOf z)

theorem ambient_cont : Continuous ambient :=
  continuous_fst.prodMk Rechart.length_cont

def embed (μ : ProbabilityMeasure NearCritical.Chart) : ProbabilityMeasure Pair :=
  μ.map ambient_cont.measurable.aemeasurable

theorem ambient_mass (z : NearCritical.Chart) :
    (finite (ambient z).2).toMeasure univ = 1 := measure_univ (μ := z.2.toMeasure)

theorem embed_cont : Continuous embed := by
  apply continuous_iff_continuousAt.mpr
  intro μ
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ μ
    (tendsto_id (α := ProbabilityMeasure NearCritical.Chart)) ambient_cont

theorem original_limit :
    Tendsto (fun a : Ico (2-1/128:ℝ) 2 => embed (law A a.property))
      (comap (fun a => a.val) (𝓝[<] (2:ℝ))) (𝓝 (embed (critical A))) :=
  (embed_cont.tendsto _).comp (near_critical A)

theorem conditioned_limit {c : ℕ → ℝ}
    (hc : ∀ n, c n ∈ Ico (2-1/128:ℝ) 2) (ht : Tendsto c atTop (𝓝 2))
    {P : ℕ → ProbabilityMeasure Motion}
    (hp : ∀ n, Conditioned A (interior (hc n)) (P n)) :
    Tendsto (fun n => embed (subcritical A (hc n) (hp n))) atTop (𝓝 (embed (critical A))) :=
  (embed_cont.tendsto _).comp (disk_limit A hc ht hp)

end Original
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
