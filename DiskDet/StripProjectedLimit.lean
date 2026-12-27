import DiskDet.StripAssembled

/-! Near-critical convergence of the projected disk in both charts. -/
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

open Semicircle Palm.MarkLimit Real
local notation "Pstd" => Loops.coordinateLaw 1
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

namespace Fixed
open DiameterGreen.Grid
variable (A : SmoothBasis) {a : ℝ} {c : ℕ → ℝ}

theorem stationary_near (hc : ∀ n, c n ∈ Ico (2-1/128:ℝ) 2)
    (ht : Tendsto c atTop (𝓝 2)) : Stationary A c :=
  stationary A (fun n => interior (hc n)) (fun n => by linarith [(hc n).1]) ht

theorem projected_joint_limit (hc : ∀ n, c n ∈ Ioo (0:ℝ) 2) (ht : Tendsto c atTop (𝓝 2)) :
    Tendsto (fun n => assembled A (c n) (low (hc n))) atTop (𝓝 (assembled A 2 high)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (le_mem_nhds
    (show (2-1/128:ℝ) < 2 by norm_num)))
  apply (tendsto_add_atTop_iff_nat N).mp
  exact (stationary A (fun n => hc (n+N)) (fun n => by
    linarith [hN (n+N) (Nat.le_add_left N n)]) ((tendsto_add_atTop_iff_nat N).mpr ht)
    ).coupling.raw_convergence

theorem projected_disk_limit (hc : ∀ n, c n ∈ Ico (2-1/128:ℝ) 2) (ht : Tendsto c atTop (𝓝 2)) :
    Tendsto (fun n => projectedDisk A (hc n)) atTop (𝓝 (projectedCritical A)) :=
  (stationary_near A hc ht).disk_limit

theorem projected_selected_limit (hc : ∀ n, c n ∈ Ico (2-1/128:ℝ) 2)
    (ht : Tendsto c atTop (𝓝 2)) :
    Tendsto (fun n => representative target (weyl_meas target) (c n) (projectedDisk A (hc n)))
      atTop (𝓝 (representative target (weyl_meas target) 2 (projectedCritical A))) :=
  (stationary_near A hc ht).selected_limit

theorem disk_from_left {f : ℝ → ProbabilityMeasure NearCritical.Chart}
    (he : ∀ a, ∀ h : a ∈ Ico (2-1/128:ℝ) 2, f a = projectedDisk A h) :
    Tendsto f (𝓝[<] 2) (𝓝 (projectedCritical A)) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  obtain ⟨ht,hs⟩ := tendsto_nhdsWithin_iff.mp hu
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((ht.eventually (le_mem_nhds
    (show (2-1/128:ℝ) < 2 by norm_num))).and hs)
  have hm (n : ℕ) : u (n+N) ∈ Ico (2-1/128:ℝ) 2 := hN (n+N) (Nat.le_add_left N n)
  apply (tendsto_add_atTop_iff_nat N).mp
  exact (projected_disk_limit A hm ((tendsto_add_atTop_iff_nat N).mpr ht)).congr'
    (Eventually.of_forall fun n => (he _ (hm n)).symm)

end Fixed
end Radius
end DiskDet.TripleAction.Strip
