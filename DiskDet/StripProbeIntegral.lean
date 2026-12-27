import DiskDet.StripProbeImage

/-! Integrating the two reflected terms and canceling finite masses. -/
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

def noise (t : ℝ) := gaussianReal 0 (varianceAt t)

theorem packet_integral (hc : 0 ≤ c) (ht : 0 < t) (d b x : ℝ) :
    (∫⁻ y, ENNReal.ofReal (packet d c b t x y) ∂noise t) =
      ENNReal.ofReal (front d t x * mass c b t x) := by
  have hm : Measurable (fun y => weight c b (x-y)) :=
    (weight_meas _ _).comp (measurable_const.sub measurable_id)
  have hf : 0 ≤ front d t x := (exp_pos _).le
  simp only [packet,ENNReal.ofReal_mul hf]
  change (∫⁻ y, ENNReal.ofReal (front d t x) * weight c b (x-y)
    ∂gaussianReal 0 (varianceAt t)) = _
  rw [lintegral_const_mul _ hm,gaussian_sub hc ht]

theorem image_integrable (ha : a ∈ Ioo (0:ℝ) 2) (hb : 0 < b) (hc : 0 ≤ c)
    (ht : 0 < t) (x : ℝ) :
    (∫⁻ y, image A a c b t x y ∂noise t) ≠ ∞ := by
  apply ne_of_lt
  refine lt_of_le_of_lt (lintegral_mono ?_) ((packet_integral hc ht (drift a) b x).trans_lt
    ENNReal.ofReal_lt_top)
  intro y
  rw [image_eq A ha hb]
  exact ENNReal.ofReal_le_ofReal (sub_le_self _ (packet_pos _ _ _ _ _ _).le)

def raw (a c b t x : ℝ) := ∫⁻ f in stay x, probe (drift a) c b x (f t) ∂process A a

theorem probe_integral (ha : a ∈ Ioo (0:ℝ) 2) (hb : 0 < b) (hc : 0 ≤ c)
    (ht : 0 < t) (hx : 0 ≤ x) :
    raw A a c b t x + ENNReal.ofReal (front (drift a) t x * mass c (-b) t x) =
      ENNReal.ofReal (front (drift a) t x * mass c b t x) := by
  let I := image A a c b t x
  have hm : Measurable I := image_meas A ha c b t x
  have hr : Measurable (fun y => I (2*x-y)) := hm.comp (measurable_const.sub measurable_id)
  have he := lintegral_congr (μ := noise t) (image_flip A ha hb c t x)
  rw [lintegral_add_left hm _,lintegral_add_left hr _,packet_integral hc ht,
    packet_integral hc ht] at he
  have hj : raw A a c b t x + (∫⁻ y, I (2*x-y) ∂noise t) = ∫⁻ y, I y ∂noise t :=
    Mirror.transition A ha hx ht.le (probe_meas _ _ _ _)
  have hf := ENNReal.add_ne_top.mp (hj.trans_ne (image_integrable A ha hb hc ht x))
  rw [← hj,add_comm (raw A a c b t x),add_assoc] at he
  exact (ENNReal.add_right_inj hf.2).mp he

theorem raw_eq (ha : a ∈ Ioo (0:ℝ) 2) (hb : 0 < b) (hc : 0 ≤ c)
    (ht : 0 < t) (hx : 0 ≤ x) :
    (raw A a c b t x).toReal =
      front (drift a) t x * (mass c b t x - mass c (-b) t x) := by
  have h := probe_integral A ha hb hc ht hx
  have hn := ENNReal.add_ne_top.mp (h.trans_ne ENNReal.ofReal_ne_top)
  have he := congrArg ENNReal.toReal h
  have hf : 0 ≤ front (drift a) t x := (exp_pos _).le
  rw [ENNReal.toReal_add hn.1 hn.2,
    ENNReal.toReal_ofReal (mul_nonneg hf (mass_pos hc ht.le _ _).le),
    ENNReal.toReal_ofReal (mul_nonneg hf (mass_pos hc ht.le _ _).le)] at he
  rw [mul_sub]
  exact eq_sub_of_add_eq he

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
