import DiskDet.StripRadialQuotient

/-! A reflected transition applied to a radial test is the positive part of a Gaussian difference. -/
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

def packet (d c b t x y : ℝ) := front d t x * exp (quad c b (x-y))

theorem packet_pos (d c b t x y : ℝ) : 0 < packet d c b t x y :=
  mul_pos (exp_pos _) (exp_pos _)

theorem packet_image (d c b t x y : ℝ) :
    packet d c b t x (2*x-y) = packet d c (-b) t x y := by
  unfold packet quad
  congr 2
  ring

theorem packet_diff (d c b t x y : ℝ) :
    packet d c b t x y - packet d c (-b) t x y =
      front d t x * (exp (-c*(x-y)^2) * wave b (x-y)) := by
  rw [packet,packet,← mul_sub,quad_diff]

def image (a c b t x : ℝ) :=
  Mirror.test A a x t (probe (drift a) c b x)

theorem image_meas (ha : a ∈ Ioo (0:ℝ) 2) (c b t x : ℝ) : Measurable (image A a c b t x) :=
  Mirror.test_meas A ha _ _ (probe_meas _ _ _ _)

theorem image_eq (ha : a ∈ Ioo (0:ℝ) 2) (hb : 0 < b) (c t x y : ℝ) :
    image A a c b t x y =
      ENNReal.ofReal (packet (drift a) c b t x y - packet (drift a) c (-b) t x y) := by
  rw [image,packet_diff]
  rcases lt_or_ge y x with h|h
  · have hx := sub_pos.mpr h
    have hd := wave_pos (drift_pos ha) hx
    rw [Mirror.test,Mirror.survive_eq A ha,Mirror.factor,probe,max_eq_left hx.le,
      ← ENNReal.ofReal_mul (ratio_nn (drift_pos ha) hb _ hx),
      ← ENNReal.ofReal_mul (exp_pos _).le,mul_left_comm, wave_factor]
    congr 1
    rw [ratio]
    field_simp
  rw [Mirror.test_zero A ha _ _ h]
  symm
  apply ENNReal.ofReal_of_nonpos
  have hw : wave b (x-y) ≤ 0 := by
    rw [wave,sub_nonpos,exp_le_exp]
    have hh := mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr h)
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hw)

theorem image_flip (ha : a ∈ Ioo (0:ℝ) 2) (hb : 0 < b) (c t x y : ℝ) :
    image A a c b t x y + ENNReal.ofReal (packet (drift a) c (-b) t x y) =
      image A a c b t x (2*x-y) + ENNReal.ofReal (packet (drift a) c b t x y) := by
  rw [image_eq A ha hb,image_eq A ha hb,packet_image,packet_image,neg_neg,
    ENNReal.ofReal_sub _ (packet_pos _ _ _ _ _ _).le,
    ENNReal.ofReal_sub _ (packet_pos _ _ _ _ _ _).le]
  rw [tsub_add_eq_max,tsub_add_eq_max,max_comm]

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
