import DiskDet.StripMovingLimit

/-! Identification of the critical chart and its subcritical counterparts in the same length convention. -/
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

open Palm.MarkLimit.Block

theorem endpoint :
    representative target (weyl_meas target) 2 (projectedCritical A) =
      combined A localCode (centered 2 (Semicircle.stretch 2 0) (criticalChart A)) := by
  let c := Fixed.approach (2-1/128)
  have hh : Stationary A c := approach_stationary A
    (show 2-1/128 ∈ Ico (2-1/128:ℝ) 2 from ⟨le_rfl,by norm_num⟩)
  have hc (n : ℕ) : c n ∈ Ico (2-1/128:ℝ) 2 :=
    ⟨by linarith [hh.near n],(hh.subcritical n).2⟩
  have hp := projected_selected_limit A hc hh.limit
  have he (n : ℕ) : representative target (weyl_meas target) (c n) (projectedDisk A (hc n)) =
      centered (c n) (Semicircle.stretch (c n) 0)
        (combined A localCode (Palm.nearChart (hh.subcritical n).1 (hh.subcritical n).2)) :=
    near_chart A (hh.subcritical n)
  simp_rw [he] at hp
  rw [← combine_shift]
  exact tendsto_nhds_unique hp (shift_limit hh.limit (combined_passage A
    (fun n => (hh.subcritical n).1) (fun n => (hh.subcritical n).2) hh.limit A))

variable (h : a ∈ Ioc (0:ℝ) 2)

def originalFamily := if hs : a < 2 then ordinary A ⟨h.1,hs⟩ else projectedCritical A

def threePoint := representative target (weyl_meas target) a (originalFamily A h)

def harmonicFamily := centered a (Semicircle.stretch a 0) (unitFamily A h)

theorem disk_split : threePoint A h = combined A localCode (harmonicFamily A h) := by
  rw [threePoint,originalFamily,harmonicFamily,unitFamily]
  by_cases hs : a < 2
  · rw [dif_pos hs,dif_pos hs]
    exact ordinary_chart A ⟨h.1,hs⟩
  have he : a = 2 := le_antisymm h.2 (not_lt.mp hs)
  subst a
  rw [dif_neg hs,dif_neg hs]
  exact endpoint A

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
