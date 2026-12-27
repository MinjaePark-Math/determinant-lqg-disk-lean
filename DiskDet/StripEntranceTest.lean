import DiskDet.StripProbeStep

/-! The apparent singularity of the normalized radial test at the entrance is removable. -/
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

theorem wave_derivative (b : ℝ) : HasDerivAt (wave b) b 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).const_mul b).div_const 2
  have he := h.exp.sub h.neg.exp
  convert he using 1
  simp

theorem wave_slope (b : ℝ) :
    Tendsto (fun x : ℝ => x⁻¹ * wave b x) (𝓝[≠] 0) (𝓝 b) := by
  have hz : wave b 0 = 0 := by simp [wave]
  simpa only [smul_eq_mul,zero_add,hz,sub_zero] using (wave_derivative b).tendsto_slope_zero

theorem normalized_zero (hd : 0 < d) (hb : 0 < b) (c : ℝ) :
    Tendsto (normalized d c b) (𝓝[≠] 0) (𝓝 1) := by
  have hh : Continuous (fun x : ℝ => exp (-c*x^2)) := by fun_prop
  have ht := ((hh.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := (0:ℝ)) (s := {(0:ℝ)}ᶜ))).mul
      ((wave_slope b).div (wave_slope d) hd.ne')).const_mul (d/b)
  rw [show d/b * (exp (-c*(0:ℝ)^2) * (b/d)) = 1 by
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,exp_zero,one_mul]
    field_simp] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have he : x ≠ 0 := hx
  rw [normalized,ratio,Pi.div_apply,mul_div_mul_left _ _ (inv_ne_zero he),mul_div_assoc]

def entrance (d c b x : ℝ) := if x = 0 then 1 else normalized d c b x

theorem wave_ne (hd : 0 < d) {x : ℝ} (hx : x ≠ 0) : wave d x ≠ 0 := by
  rcases hx.lt_or_gt with h|h
  · have he := (wave_pos hd (neg_pos.mpr h)).ne'
    rwa [wave_neg,neg_ne_zero] at he
  exact (wave_pos hd h).ne'

theorem entrance_cont (hd : 0 < d) (hb : 0 < b) (c : ℝ) :
    Continuous (entrance d c b) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x = 0
  · subst x
    rw [continuousAt_iff_punctured_nhds]
    simp only [entrance,if_true]
    refine (normalized_zero hd hb c).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [entrance,if_neg (show x ≠ 0 from hx)]
  have hw := wave_ne hd h
  have hc : ContinuousAt (normalized d c b) x := by
    unfold normalized ratio
    have hm (k : ℝ) : Continuous (wave k) := by unfold wave; fun_prop
    exact continuousAt_const.mul (((show Continuous (fun y => exp (-c*y^2)) by
      fun_prop).continuousAt.mul (hm b).continuousAt).div (hm d).continuousAt hw)
  apply hc.congr
  filter_upwards [eventually_ne_nhds h] with y hy
  simp [entrance,hy]

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
