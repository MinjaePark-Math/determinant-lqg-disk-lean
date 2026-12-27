import DiskDet.StripPeakIndependent

/-! The positive time side is the weak limit under survival at all nonnegative lattice times. -/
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
open scoped BoundedContinuousFunction
local notation "BC" => Motion →ᵇ ℝ≥0

def process (a : ℝ) := freeSource.map (plus ∘ origin A a)

instance process_prob (a : ℝ) : IsProbabilityMeasure (process A a) :=
  Measure.isProbabilityMeasure_map (plus_meas.comp (origin_meas A a)).aemeasurable

def survival (a : ℝ) (n : ℕ) := process A a (future n)

theorem survival_le (a : ℝ) (n : ℕ) : survival A a n ≤ 1 := prob_le_one

theorem unit_limit (ha : a ∈ Ioo (0:ℝ) 2) :
    Tendsto (fun n => total A a n (testPair 1 1)) atTop (𝓝 (peakMass A ha)) := by
  have h : result A ha 1 1 = 1 := by simp [result,testPair,together]
  simpa only [h,mul_one] using test_limit A ha 1 1

theorem test_eq (a : ℝ) (n : ℕ) (F : BC) :
    total A a n (testPair F 1) =
      (places n).card * ((∫⁻ g in future n, (F g : ℝ≥0∞) ∂process A a) *
        leftTest A a n (fun _ => 1)) := by
  rw [testPair,total_product A a n F.continuous.measurable.coe_nnreal_ennreal
    (1 : BC).continuous.measurable.coe_nnreal_ennreal,rightTest,
    lintegral_indicator (future_meas n)]
  rfl

theorem unit_eq (a : ℝ) (n : ℕ) :
    total A a n (testPair 1 1) =
      (places n).card * (survival A a n * leftTest A a n (fun _ => 1)) := by
  rw [test_eq]
  simp [survival]

theorem survival_ne (ha : a ∈ Ioo (0:ℝ) 2) : ∀ᶠ n in atTop, survival A a n ≠ 0 := by
  filter_upwards [(unit_limit A ha).eventually_ne (peakMass_ne A ha)] with n hn h
  exact hn (by simp [unit_eq,h])

theorem conditional_test (ha : a ∈ Ioo (0:ℝ) 2) (F : BC) :
    Tendsto (fun n => (∫⁻ g in future n, (F g : ℝ≥0∞) ∂process A a) / survival A a n)
      atTop (𝓝 (∫⁻ g, (F g : ℝ≥0∞) ∂(centeredLaw A ha).toMeasure.map plus)) := by
  have ht := ENNReal.Tendsto.div (test_limit A ha F 1) (.inr (peakMass_ne A ha))
    (unit_limit A ha) (.inl (peakMass_finite_all A ha))
  have heq : peakMass A ha * result A ha F 1 / peakMass A ha = result A ha F 1 := by
    rw [div_eq_mul_inv,mul_assoc,← div_eq_mul_inv,
      ENNReal.mul_div_cancel (peakMass_ne A ha) (peakMass_finite_all A ha)]
  rw [heq] at ht
  have he : result A ha F 1 = ∫⁻ g, (F g : ℝ≥0∞) ∂(centeredLaw A ha).toMeasure.map plus := by
    rw [lintegral_map F.continuous.measurable.coe_nnreal_ennreal plus_meas]
    simp [result,testPair,together]
  rw [← he]
  apply ht.congr'
  filter_upwards [(unit_limit A ha).eventually_ne (peakMass_ne A ha),
    (unit_limit A ha).eventually_ne (peakMass_finite_all A ha),survival_ne A ha] with n h k e
  apply (ENNReal.div_eq_div_iff e ((survival_le A a n).trans_lt ENNReal.one_lt_top).ne h k).mpr
  rw [unit_eq,test_eq]
  ac_rfl

end Contest
end DiskDet.DiameterGreen.Grid
