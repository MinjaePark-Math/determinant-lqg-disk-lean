import DiskDet.StripPeakStamp
import DiskDet.StripPeakMirror

/-! The exponential peak weight as a measurable functional of the path. -/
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


def level (a : ℝ) (f : Motion) (s : ℝ) := f s - drift a * |s|

def viewAt (a : ℝ) (f : Motion) (s : ℝ) : Motion where
  toFun t := level a f (t+s) - level a f s
  continuous_toFun := (((f.continuous.sub (continuous_const.mul continuous_abs)).comp
    (continuous_id.add continuous_const))).sub continuous_const

theorem level_meas {u : Motion → ℝ} (hu : Measurable u) :
    Measurable (fun f => level a f (u f)) :=
  ((show Continuous (fun z : Motion × ℝ => z.1 z.2) from
    continuous_fst.eval continuous_snd).measurable.comp
      (measurable_id.prodMk hu)).sub (measurable_const.mul hu.abs)

theorem viewAt_meas (a : ℝ) : Measurable (fun f => viewAt a f (stamp a f)) := by
  apply eval_embed.measurable_comp_iff.mp
  exact measurable_pi_lambda _ fun i =>
    (level_meas (a := a) ((measurable_const (a := (i:ℝ))).add (stamp_meas a))).sub
      (level_meas (a := a) (stamp_meas a))

def biased (a : ℝ) (F : Motion → ℝ≥0∞) :=
  (peakIn a (Icc 0 1)).indicator (fun f =>
    ENNReal.ofReal (exp (drift a * level a f (stamp a f))) * F (viewAt a f (stamp a f)))

theorem biased_meas (a : ℝ) {F : Motion → ℝ≥0∞} (hf : Measurable F) : Measurable (biased a F) :=
  (((measurable_const.mul (level_meas (a := a) (stamp_meas a))).exp.ennreal_ofReal).mul
    (hf.comp (viewAt_meas a))).indicator (peak_closed _ isCompact_Icc).measurableSet

theorem biased_at (F : Motion → ℝ≥0∞) {f : Motion} {s : ℝ}
    (hs : ∀ t, topAt a f t ↔ t = s) :
    biased a F f = (Icc (0:ℝ) 1).indicator
      (fun _ => ENNReal.ofReal (exp (drift a * level a f s)) * F (viewAt a f s)) s := by
  have he : f ∈ peakIn a (Icc 0 1) ↔ s ∈ Icc 0 1 := by
    constructor
    · rintro ⟨t,ht,h⟩
      exact (hs t).mp h ▸ ht
    exact fun h => ⟨s,h,(hs s).mpr rfl⟩
  by_cases h : s ∈ Icc (0:ℝ) 1
  · have hk := (hs _).mp (stamp_spec (he.mpr h)).2
    rw [biased,indicator_of_mem (he.mpr h),hk,indicator_of_mem h]
  rw [biased,indicator_of_notMem (mt he.mp h),indicator_of_notMem h]

theorem level_reflected (a : ℝ) (ω : Ω) (t : ℝ) :
    level a (reflected A (drift a) ω) t =
      level a (path A ω) (1-t) - level a (path A ω) 1 := by
  simp only [level,reflected,Function.comp_apply,reverse,recut,moved,
    ContinuousMap.coe_mk,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,ramp,
    sub_zero,abs_zero,abs_one,sub_self,add_sub_cancel_right,abs_neg,
    show -t+1 = 1-t by ring]
  ring


end DiskDet.DiameterGreen.Grid
