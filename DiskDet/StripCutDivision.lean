import DiskDet.StripFutureLaw

/-! The probability of future survival is strictly positive at every positive cut under the centered law. -/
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

def alive (a t : ℝ) (f : Motion) := kernel (drift a) (max (-f t) 0)

theorem alive_cont (a t : ℝ) : Continuous (alive a t) := by
  unfold alive kernel
  fun_prop

theorem alive_nn (ha : a ∈ Ioo (0:ℝ) 2) (t : ℝ) (f : Motion) : 0 ≤ alive a t f := by
  apply sub_nonneg.mpr
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (drift_pos ha).le) (le_max_right _ _))

theorem right_neg (ha : a ∈ Ioo (0:ℝ) 2) (ht : 0 < t) :
    ∀ᵐ f ∂(rightLaw A ha).toMeasure, f t < 0 := by
  rw [rightLaw,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff plus_meas.aemeasurable (measurableSet_lt
    (continuous_eval_const t).measurable measurable_const)).mpr
  change ∀ᵐ g ∂(peakMass A ha)⁻¹ • centeredMeasure A ha, plus g t < 0
  apply Measure.ae_smul_measure
  apply (ae_map_iff (centered_meas A ha).aemeasurable
    (measurableSet_lt ((continuous_eval_const t).measurable.comp plus_meas) measurable_const)).mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [centered_strict A ha] with ω hω
  exact hω |t| (abs_pos.mpr ht.ne').ne'

theorem alive_pos (ha : a ∈ Ioo (0:ℝ) 2) (ht : 0 < t) :
    ∀ᵐ f ∂(rightLaw A ha).toMeasure, 0 < alive a t f := by
  filter_upwards [right_neg A ha ht] with f hf
  apply sub_pos.mpr
  rw [Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (drift_pos ha))
    ((neg_pos.mpr hf).trans_le (le_max_left _ _))

theorem reward_le (ha : a ∈ Ioo (0:ℝ) 2) (hg : ∀ f, G f ≤ 1) (t : ℝ) (f : Motion) :
    reward A a G (-f t) ≤ alive a t f := by
  rw [alive,← remain_eq A ha]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (test_bound hg _ _)

def cutOff (a t ε : ℝ) (H : Motion → ℝ≥0∞) (p : Motion) :=
  H p * ENNReal.ofReal (ε / (alive a t p + ε))

theorem cutOff_test (ha : a ∈ Ioo (0:ℝ) 2) (t : ℝ) {ε : ℝ} (he : 0 < ε)
    (hm : Measurable H) (hc : Continuous (fun f => (H f).toReal)) (hh : ∀ f, H f ≤ 1) :
    Measurable (cutOff a t ε H) ∧ Continuous (fun f => (cutOff a t ε H f).toReal) ∧
      ∀ f, cutOff a t ε H f ≤ 1 := by
  have hp (f) := add_pos_of_nonneg_of_pos (alive_nn ha t f) he
  have hv : Continuous (fun f => ε / (alive a t f + ε)) :=
    continuous_const.div ((alive_cont a t).add continuous_const) (fun f => (hp f).ne')
  refine ⟨hm.mul hv.measurable.ennreal_ofReal,?_,?_⟩
  · simp only [cutOff,ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (div_nonneg he.le (hp _).le)]
    exact hc.mul hv
  intro f
  exact mul_le_one' (hh f) (ENNReal.ofReal_le_one.mpr
    ((div_le_one (hp f)).mpr (le_add_of_nonneg_left (alive_nn ha _ _))))

theorem cutOff_eval (ha : a ∈ Ioo (0:ℝ) 2) (ht : 0 ≤ t) {ε : ℝ} (he : 0 < ε)
    (H : Motion → ℝ≥0∞) (f : Motion) :
    (cutOff a t ε H (history t f)).toReal =
      (H (history t f)).toReal * (ε / (alive a t f + ε)) := by
  have hx : alive a t (history t f) = alive a t f := by rw [alive,hist_eval ht]; rfl
  rw [cutOff,hx,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (div_nonneg he.le (add_nonneg (alive_nn ha t f) he.le))]

theorem quotient_limit (ha : a ∈ Ioo (0:ℝ) 2) (ht : 0 < t) {X : Motion → ℝ}
    (hc : Continuous X) (hb : ∀ f, |X f| ≤ alive a t f) :
    Tendsto (fun n : ℕ => ∫ f, X f / (alive a t f + 1 / ((n:ℝ)+1)) ∂(rightLaw A ha).toMeasure)
      atTop (𝓝 (∫ f, X f / alive a t f ∂(rightLaw A ha).toMeasure)) := by
  have hp (n : ℕ) (f) : 0 < alive a t f + 1 / ((n:ℝ)+1) :=
    add_pos_of_nonneg_of_pos (alive_nn ha t f) (by positivity)
  apply tendsto_integral_of_dominated_convergence (fun _ => 1) _ (integrable_const _)
  · intro n
    apply Eventually.of_forall
    intro f
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (hp n f),div_le_one (hp n f)]
    exact (hb _).trans (le_add_of_nonneg_right (by positivity))
  · filter_upwards [alive_pos A ha ht] with f hf
    have h := tendsto_const_nhds (x := alive a t f) |>.add
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h
    exact tendsto_const_nhds.div h hf.ne'
  intro n
  exact (hc.div ((alive_cont a t).add continuous_const) (fun f => (hp n f).ne')).aestronglyMeasurable

def firstTest (a t : ℝ) (H G : Motion → ℝ≥0∞) (f : Motion) :=
  (H (history t f)).toReal * (G (restart t f)).toReal * alive a t f

def secondTest (a t : ℝ) (H G : Motion → ℝ≥0∞) (f : Motion) :=
  (H (history t f)).toReal * reward A a G (-f t)

theorem divide_eq (ha : a ∈ Ioo (0:ℝ) 2) (ht : 0 ≤ t) {ε : ℝ} (he : 0 < ε)
    (hm : Measurable H) (hc : Continuous (fun f => (H f).toReal)) (hh : ∀ f, H f ≤ 1)
    (hgm : Measurable G) (hgc : Continuous (fun f => (G f).toReal)) (hg : ∀ f, G f ≤ 1) :
    (∫ f, firstTest a t H G f / (alive a t f + ε) ∂(rightLaw A ha).toMeasure) =
      ∫ f, secondTest A a t H G f / (alive a t f + ε) ∂(rightLaw A ha).toMeasure := by
  obtain ⟨hu,hv,hw⟩ := cutOff_test ha t he hm hc hh
  have h := future_law A ha ht hu hv hw hgm hgc hg
  simp only [cutOff_eval ha ht he] at h
  apply mul_left_cancel₀ he.ne'
  rw [← integral_const_mul,← integral_const_mul]
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards with f
    unfold firstTest alive
    ring
  apply integral_congr_ae
  filter_upwards with f
  unfold secondTest reward testMass
  ring

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
