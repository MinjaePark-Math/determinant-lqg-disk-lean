import DiskDet.StripOriginalLaw

/-! The normalized disk in its original coordinates with independent conditioned half-paths. -/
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

open Grid.Contest

def subcritical (ha : a ∈ Ico (2-1/128:ℝ) 2) {P : ProbabilityMeasure Motion}
    (hp : Conditioned A (interior ha) P) := disk (valid A ha hp)

def critical := disk (valid_critical A)

theorem disk_congr {μ ν : ProbabilityMeasure Pair} (hm : Valid a (records μ))
    (hn : Valid a (records ν)) (h : μ = ν) : disk hm = disk hn := by
  subst ν
  rfl

theorem subcritical_eq (ha : a ∈ Ico (2-1/128:ℝ) 2) {P : ProbabilityMeasure Motion}
    (hp : Conditioned A (interior ha) P) :
    subcritical A ha hp = projectedDisk A ha :=
  disk_congr _ _ (raw_eq A _ _ (conditioned_unique A _ hp))

theorem critical_eq : critical A = projectedCritical A :=
  disk_congr _ _ (raw_eq A _ _ (bessel_law A))

theorem unbiased :
    critical A = (records (raw A (by norm_num : (0:ℝ) < 2) high (bessel A))).map
      (unit_meas 2).aemeasurable := by
  unfold critical disk
  simp only [critical_unbiased]

variable {c : ℕ → ℝ}

theorem disk_limit (hc : ∀ n, c n ∈ Ico (2-1/128:ℝ) 2) (ht : Tendsto c atTop (𝓝 2))
    {P : ℕ → ProbabilityMeasure Motion}
    (hp : ∀ n, Conditioned A (interior (hc n)) (P n)) :
    Tendsto (fun n => subcritical A (hc n) (hp n)) atTop (𝓝 (critical A)) := by
  simp only [subcritical_eq,critical_eq]
  exact projected_disk_limit A hc ht

def law (ha : a ∈ Ico (2-1/128:ℝ) 2) :=
  subcritical A ha (centered_conditioned A (interior ha))

theorem near_critical :
    Tendsto (fun a : Ico (2-1/128:ℝ) 2 => law A a.property)
      (comap (fun a => a.val) (𝓝[<] (2:ℝ))) (𝓝 (critical A)) := by
  let f : ℝ → ProbabilityMeasure NearCritical.Chart := fun a =>
    if h : a ∈ Ico (2-1/128:ℝ) 2 then law A h else critical A
  have h : Tendsto f (𝓝[<] 2) (𝓝 (projectedCritical A)) :=
    disk_from_left A (by
      intro a ha
      simp only [f,dif_pos ha,law,subcritical_eq])
  rw [critical_eq]
  exact (h.comp (tendsto_comap : Tendsto (fun a : Ico (2-1/128:ℝ) 2 => a.val) _
    (𝓝[<] (2:ℝ)))).congr' (Eventually.of_forall fun a => by simp only [Function.comp_apply,f,dif_pos a.property])

end Original
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
