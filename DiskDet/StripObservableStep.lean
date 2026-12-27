import DiskDet.StripJointRestart

/-! One-step transfer at positive starting distance, with the exact normalization of the radial test. -/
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

namespace Transfer
variable {b c u v : ℝ}

open Joint

def observable (d c b x : ℝ) := ENNReal.ofReal (normalized d c b x)

theorem observable_meas (d c b : ℝ) : Measurable (observable d c b) := by
  unfold observable normalized ratio wave
  fun_prop

theorem observable_eq (hd : 0 < d) (hb : 0 < b) (c x y : ℝ) :
    observable d c b (x-y) = ENNReal.ofReal (d/b) * probe d c b x y := by
  rw [observable,normalized,ENNReal.ofReal_mul (div_pos hd hb).le,probe]

theorem raw_ne_top (ha : a ∈ Ioo (0:ℝ) 2) (hb : 0 < b) (hc : 0 ≤ c)
    (ht : 0 < t) (hx : 0 < x) :
    raw A a c b t x ≠ ∞ :=
  (ENNReal.add_ne_top.mp ((probe_integral A ha hb hc ht hx.le).trans_ne
    ENNReal.ofReal_ne_top)).1

theorem observable_step (ha : a ∈ Ioo (0:ℝ) 2) (hb : 0 < b) (hc : 0 ≤ c)
    (ht : 0 < t) (hx : 0 < x) :
    (∫⁻ g in stay x, observable (drift a) c b (x - g t) ∂process A a) /
      process A a (stay x) =
      ENNReal.ofReal (step (drift a) c b t) *
        observable (drift a) (c/scale c t) (b/scale c t) x := by
  have hd := drift_pos ha
  have hm : Measurable (fun g : Motion => probe (drift a) c b x (g t)) := (probe_meas (drift a) c b x).comp (continuous_eval_const t).measurable
  simp only [observable_eq hd hb]
  rw [lintegral_const_mul _ (show Measurable (fun g : Motion => probe (drift a) c b x (g t))
    from hm),mul_div_assoc]
  have hp : 0 < step (drift a) c b t := by
    have hs := scale_pos hc ht.le
    unfold step prefactor
    positivity
  have he := congrArg ENNReal.ofReal (probe_step A ha hb hc ht hx)
  have hn : (process A a (stay x)).toReal = kernel (drift a) x := by
    simpa only [max_eq_left hx.le] using remain_eq A ha x
  rw [← hn,← ENNReal.toReal_div,ENNReal.ofReal_mul (div_pos hd hb).le,
    ENNReal.ofReal_mul hp.le] at he
  have hnz : process A a (stay x) ≠ 0 := by
    have hw := wave_pos hd hx
    rw [kernel_gap] at hn
    exact fun h => (mul_pos (exp_pos _) hw).ne' (hn.symm.trans
      (by rw [h,ENNReal.toReal_zero]))
  rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top (raw_ne_top A ha hb hc ht hx) hnz)] at he
  exact he

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
