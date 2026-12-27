import DiskDet.StripLinkedPaths

/-! Passing from continuous product tests to arbitrary nonnegative joint tests of the two paths. -/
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

namespace Contest
variable {H : ℝ → ℝ} {i j : ℤ} {n : ℕ} {T R : ℝ}


open Direction

namespace Crossing
variable {f : Motion} {d x t : ℝ} {k l : ℕ}

variable {G H : Motion → ℝ≥0∞}

namespace Joint
open scoped BoundedContinuousFunction

def jointTest (H G : Motion → ℝ≥0∞) (z : Motion × Motion) := H z.1 * G z.2

theorem jt_meas (hh : Nice H) (hg : Nice G) : Measurable (jointTest H G) :=
  (hh.meas.comp measurable_fst).mul (hg.meas.comp measurable_snd)

theorem finite_test {μ : Measure (Motion × Motion)} [IsFiniteMeasure μ]
    (hh : Nice H) (hg : Nice G) : (∫⁻ z, jointTest H G z ∂μ) ≠ ∞ := by
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => 1)
    (fun _ => mul_le_one' (hh.le _) (hg.le _))) ?_)
  rw [lintegral_const,one_mul]
  exact measure_lt_top _ _

theorem test_law (ha : a ∈ Ioo (0:ℝ) 2) (ht : 0 ≤ t) (hh : Nice H) (hg : Nice G) :
    (∫⁻ z, jointTest H G z ∂weighted A ha t) = ∫⁻ z, jointTest H G z ∂linked A ha t := by
  have hl := finite_test (μ := weighted A ha t) hh hg
  have hr := finite_test (μ := linked A ha t) hh hg
  rw [← ENNReal.ofReal_toReal hl,← ENNReal.ofReal_toReal hr]
  congr 1
  have he := future_law A ha ht hh.meas hh.cont hh.le hg.meas hg.cont hg.le
  rw [weighted_eval A ha t (jt_meas hh hg),linked_eval A ha ht (jt_meas hh hg)]
  refine Eq.trans ?_ (he.trans ?_)
  · have hm : Measurable (fun f => openMass A a t f * jointTest H G (splitAt t f)) :=
      (open_meas A ha t).mul ((jt_meas hh hg).comp (split_meas t))
    rw [← integral_toReal hm.aemeasurable (Eventually.of_forall fun f => ?_)]
    · apply integral_congr_ae
      filter_upwards with f
      rw [ENNReal.toReal_mul,open_eq A ha,mul_comm,alive,jointTest,ENNReal.toReal_mul]
      rfl
    exact lt_of_le_of_lt (mul_le_one' prob_le_one (mul_le_one' (hh.le _) (hg.le _)))
      ENNReal.one_lt_top
  let B := fun f : Motion => ∫⁻ g in stay (-f t), jointTest H G (history t f,g) ∂process A a
  have hb : Measurable B := by
    have hj : Measurable (fun z : Motion × Motion => jointTest H G (history t z.1,z.2)) :=
      (jt_meas hh hg).comp (((history_meas t).comp measurable_fst).prodMk measurable_snd)
    have hv := (hj.indicator (allowed_meas t)).lintegral_prod_right' (ν := process A a)
    have hx : B = _ := show B = (fun p => ∫⁻ g, (allowed t).indicator
        (fun z => jointTest H G (history t z.1,z.2)) (p,g) ∂process A a) from by
      funext p
      unfold B
      rw [← lintegral_indicator (stay_closed _).measurableSet]
      rfl
    exact hx.symm ▸ hv
  have hn (f) : B f < ∞ :=
    lt_of_le_of_lt (test_bound (fun _ => mul_le_one' (hh.le _) (hg.le _)) _ _) (measure_lt_top _ _)
  change _ = (∫⁻ f, B f ∂(rightLaw A ha).toMeasure).toReal
  rw [← integral_toReal hb.aemeasurable (Eventually.of_forall hn)]
  apply integral_congr_ae
  filter_upwards with f
  simp only [B,jointTest,lintegral_const_mul _ hg.meas,ENNReal.toReal_mul]

theorem joint_law (ha : a ∈ Ioo (0:ℝ) 2) (ht : 0 ≤ t) :
    weighted A ha t = linked A ha t :=
  joint_ext fun _ _ hh hg => test_law A ha ht hh hg

end Joint

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
