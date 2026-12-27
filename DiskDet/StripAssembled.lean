import DiskDet.StripOriginal
import DiskDet.StripEachHalf

/-! The joint law at each parameter is independent of the sequence used to approach two. -/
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

def assembled (a : ℝ) (d : Source) :=
  (paths.bands ((projection A).lateral a d) a).joint a freeSource (driver A)
    (original_meas (projection A).Y_meas (measurable_id (α := Trajectory)) a)

theorem stationary (hc : ∀ n, c n ∈ Ioo (0:ℝ) 2) (hn : ∀ n, 2-c n ≤ 1/128)
    (ht : Tendsto c atTop (𝓝 2)) : Stationary A c :=
  ⟨hc,hn,ht,fun n => each_half A (hc n)⟩

def approach (a : ℝ) (n : ℕ) := 2 - (2-a)*(1/(n+1))

theorem approach_stationary (ha : a ∈ Ico (2-1/128:ℝ) 2) : Stationary A (approach a) := by
  have hh (n : ℕ) : 0 < (2-a)*(1/((n:ℝ)+1)) ∧ (2-a)*(1/((n:ℝ)+1)) ≤ 1/128 := by
    have hp : 0 < 2-a := sub_pos.mpr ha.2
    have h : 1/((n:ℝ)+1) ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ (by simp)
    exact ⟨by positivity,(mul_le_of_le_one_right hp.le h).trans (by linarith [ha.1])⟩
  apply stationary
  · intro n
    unfold approach
    exact ⟨by linarith [(hh n).2],by linarith [(hh n).1]⟩
  · intro n
    unfold approach
    linarith [(hh n).2]
  · have hl : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [mul_zero,sub_zero] using
      (tendsto_const_nhds (x := (2:ℝ))).sub (hl.const_mul (2-a))

theorem interior (ha : a ∈ Ico (2-1/128:ℝ) 2) : a ∈ Ioo (0:ℝ) 2 :=
  ⟨by linarith [ha.1],ha.2⟩

theorem assembled_valid (ha : a ∈ Ico (2-1/128:ℝ) 2) :
    Valid a (records (assembled A a (low (interior ha)))) := by
  have h := approach_stationary A ha
  have ht (b : ℝ) (hb : b ∈ Ioo (0:ℝ) 2) (he : b = a)
      (hv : Valid b (records (assembled A b (low hb)))) :
      Valid a (records (assembled A a (low (interior ha)))) := by
    subst b
    exact hv
  exact ht _ (h.subcritical 0) (by simp [approach]) (h.coupling.admissible 0)

theorem endpoint_valid : Valid 2 (records (assembled A 2 high)) :=
  valid_two (records_positive (approach_stationary A
    (show 2-1/128 ∈ Ico (2-1/128:ℝ) 2 from ⟨le_rfl,by norm_num⟩)).coupling.endpoint_positive)

def projectedDisk (ha : a ∈ Ico (2-1/128:ℝ) 2) := disk (assembled_valid A ha)

def projectedCritical := disk (endpoint_valid A)

end Fixed
end Radius
end DiskDet.TripleAction.Strip
