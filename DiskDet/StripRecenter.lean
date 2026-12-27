import DiskDet.StripPeakTime

/-! Move the maximum to zero and subtract its value. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)

variable {a : ℝ}

def peakValue (ha : a ∈ Ioo (0:ℝ) 2) (ω : FreeSample) := height A a ω (peakTime A ha ω)

theorem height_at_meas (a : ℝ) {u : FreeSample → ℝ} (hu : Measurable u) :
    Measurable (fun ω => height A a ω (u ω)) :=
  ((show Continuous (fun z : Motion × ℝ => z.1 z.2) from
    continuous_fst.eval continuous_snd).measurable.comp
      ((path_meas A).prodMk hu)).sub (measurable_const.mul hu.abs)

theorem peakValue_meas (ha : a ∈ Ioo (0:ℝ) 2) : Measurable (peakValue A ha) :=
  height_at_meas A a (peakTime_meas A ha)

def centeredPath (ha : a ∈ Ioo (0:ℝ) 2) (ω : FreeSample) : Motion where
  toFun t := height A a ω (t + peakTime A ha ω) - peakValue A ha ω
  continuous_toFun := ((height_cont A a ω).comp (continuous_id.add continuous_const)).sub
    continuous_const

theorem centered_meas (ha : a ∈ Ioo (0:ℝ) 2) : Measurable (centeredPath A ha) := by
  let ev := fun f : Motion => fun j : ℚ => f (j:ℝ)
  have he : MeasurableEmbedding ev := by
    apply Continuous.measurableEmbedding (continuous_pi fun _ => continuous_eval_const _)
    intro f g h
    exact ContinuousMap.ext (congrFun (Rat.denseRange_cast.equalizer f.continuous g.continuous h))
  apply he.measurable_comp_iff.mp
  exact measurable_pi_lambda _ fun j =>
    (height_at_meas A a ((measurable_const (a := (j:ℝ))).add (peakTime_meas A ha))).sub
      (peakValue_meas A ha)

theorem centered_zero (ha : a ∈ Ioo (0:ℝ) 2) (ω : FreeSample) :
    centeredPath A ha ω 0 = 0 := by simp [centeredPath,peakValue]

theorem centered_strict (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ ω ∂freeSource, ∀ t : ℝ, t ≠ 0 → centeredPath A ha ω t < 0 := by
  filter_upwards [peakTime_spec A ha] with ω h t ht
  let s := peakTime A ha ω
  have hs := (h s).mpr rfl
  change height A a ω (t+s) - height A a ω s < 0
  apply sub_neg.mpr
  by_contra! he
  have hm : topAt a (path A ω) (t+s) := fun u => (hs u).trans he
  exact ht (add_right_cancel ((h _).mp hm |>.trans (zero_add s).symm))

theorem centered_restore (ha : a ∈ Ioo (0:ℝ) 2) (ω : FreeSample) (t c : ℝ) :
    centeredPath A ha ω (t-peakTime A ha ω) + (c+peakValue A ha ω) =
      path A ω t - drift a * |t| + c := by
  simp only [centeredPath,ContinuousMap.coe_mk,sub_add_cancel,height]
  ring

end DiskDet.DiameterGreen.Grid
