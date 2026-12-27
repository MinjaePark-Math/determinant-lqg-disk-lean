import DiskDet.StripGridTests

/-! Factorization passes to the centered probability measure using the finite, positive window mass. -/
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

theorem result_factor (ha : a ∈ Ioo (0:ℝ) 2) (F G : BC) :
    result A ha F G = result A ha F 1 * result A ha 1 G := by
  have lim (f g j k : BC) :
      Tendsto (fun n => total A a n (testPair f g) * total A a n (testPair j k)) atTop
        (𝓝 (peakMass A ha * result A ha f g * (peakMass A ha * result A ha j k))) :=
    ENNReal.Tendsto.mul (test_limit A ha f g)
      (.inr (ENNReal.mul_ne_top (peakMass_finite_all A ha) (result_ne A ha j k)))
      (test_limit A ha j k)
      (.inr (ENNReal.mul_ne_top (peakMass_finite_all A ha) (result_ne A ha f g)))
  have hl := lim F G 1 1
  have hr := lim F 1 1 G
  have he := tendsto_nhds_unique (hl.congr' (Eventually.of_forall fun n =>
    show total A a n (testPair F G) * total A a n (testPair 1 1) =
        total A a n (testPair F 1) * total A a n (testPair 1 G) from
      total_cross A a n F.continuous.measurable.coe_nnreal_ennreal
        G.continuous.measurable.coe_nnreal_ennreal)) hr
  have h₀ : result A ha 1 1 = 1 := by
    simp [result,testPair,together]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (peakMass A ha) (result A ha F 1),h₀,mul_one] at he
  exact (ENNReal.mul_right_inj (mul_ne_zero (peakMass_ne A ha) (peakMass_ne A ha))
    (ENNReal.mul_ne_top (peakMass_finite_all A ha) (peakMass_finite_all A ha))).mp he

theorem peak_tests (ha : a ∈ Ioo (0:ℝ) 2) (F G : BC) :
    let μ := (centeredLaw A ha).toMeasure
    (∫⁻ g, (F (plus g) : ℝ≥0∞) * (G (minus g) : ℝ≥0∞) ∂μ) =
      (∫⁻ g, (F (plus g) : ℝ≥0∞) ∂μ) * ∫⁻ g, (G (minus g) : ℝ≥0∞) ∂μ := by
  simpa only [result,testPair,together,show ∀ x, (1 : BC) x = 1 from fun _ => rfl,
    ENNReal.coe_one,mul_one,one_mul] using result_factor A ha F G

end Contest
end DiskDet.DiameterGreen.Grid
