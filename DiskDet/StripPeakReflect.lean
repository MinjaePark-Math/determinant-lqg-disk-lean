import DiskDet.StripPeakBias

/-! Reflection sends the peak time to its complement and cancels the change of density. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)


local notation "Ω" => FreeSample
variable {a r : ℝ}


theorem reflected_max {ω : Ω} {T : ℝ} (h : ∀ t, topAt a (path A ω) t ↔ t = T) (s : ℝ) :
    topAt a (reflected A (drift a) ω) s ↔ s = 1-T := by
  have he : topAt a (reflected A (drift a) ω) s ↔ topAt a (path A ω) (1-s) := by
    change (∀ t, level a _ t ≤ level a _ s) ↔ (∀ t, level a _ t ≤ level a _ (1-s))
    simp only [level_reflected,sub_le_sub_iff_right]
    exact ⟨fun h t => by simpa only [sub_sub_cancel] using h (1-t),fun h t => h (1-t)⟩
  rw [he,h]
  constructor <;> intro e <;> linarith

theorem reflected_view (a : ℝ) (ω : Ω) (T : ℝ) :
    viewAt a (reflected A (drift a) ω) (1-T) = reverse (viewAt a (path A ω) T) := by
  apply ContinuousMap.ext
  intro t
  simp only [viewAt,reverse,ContinuousMap.coe_mk,level_reflected,sub_sub_cancel,
    sub_sub_sub_cancel_right,show 1-(t+(1-T)) = -t+T by ring]

theorem reflected_bias (ha : a ∈ Ioo (0:ℝ) 2) (F : Motion → ℝ≥0∞) :
    ∀ᵐ ω ∂freeSource,
      weightAtOne A (drift a) ω * biased a F (reflected A (drift a) ω) =
        peakWeight A ha ω * F (reverse (centeredPath A ha ω)) := by
  filter_upwards [peakTime_spec A ha,modification A 1] with ω h k
  let T := peakTime A ha ω
  have hv : 1-T ∈ Icc (0:ℝ) 1 ↔ T ∈ Icc (0:ℝ) 1 := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [biased_at F (reflected_max A h)]
  change path A ω 1 = radial A 1 ω at k
  by_cases ht : T ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem (hv.mpr ht),peakWeight,indicator_of_mem ht,reflected_view,
      ← mul_assoc,level_reflected,sub_sub_cancel]
    refine congrArg (· * F (reverse (centeredPath A ha ω))) ?_
    rw [weightAtOne,Function.comp_apply,HalfPlane.tilt,← ENNReal.ofReal_mul (exp_pos _).le,
      ← exp_add,← k]
    congr 2
    change _ = drift a * level a (path A ω) T
    simp only [T,level,abs_one]
    ring
  rw [indicator_of_notMem (mt hv.mp ht),peakWeight,indicator_of_notMem ht,mul_zero,zero_mul]


end DiskDet.DiameterGreen.Grid
