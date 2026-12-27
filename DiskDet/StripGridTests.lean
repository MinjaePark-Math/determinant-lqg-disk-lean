import DiskDet.StripGridProduct

/-! Convergence of products of bounded continuous tests on the two halves. -/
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

theorem plus_cont : Continuous plus :=
  ContinuousMap.continuous_precomp (Z := ℝ) (⟨fun t : ℝ => |t|,continuous_abs⟩ : Motion)

theorem minus_cont : Continuous minus :=
  ContinuousMap.continuous_precomp (Z := ℝ) (⟨fun t : ℝ => -|t|,continuous_abs.neg⟩ : Motion)

def testPair (F G : BC) := together (fun g => (F g : ℝ≥0∞)) (fun g => (G g : ℝ≥0∞))

theorem testPair_cont (F G : BC) : Continuous (testPair F G) := by
  have h := ENNReal.continuous_coe.comp
    ((F.continuous.comp plus_cont).mul (G.continuous.comp minus_cont))
  simpa only [Function.comp_def,ENNReal.coe_mul] using h

def cost (F G : BC) : ℝ≥0∞ := (nndist F 0 : ℝ≥0∞) * (nndist G 0 : ℝ≥0∞)

theorem cost_ne (F G : BC) : cost F G ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top

theorem test_le (F G : BC) (g : Motion) : testPair F G g ≤ cost F G :=
  mul_le_mul' (ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound F _))
    (ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound G _))

def result (ha : a ∈ Ioo (0:ℝ) 2) (F G : BC) :=
  ∫⁻ g, testPair F G g ∂(centeredLaw A ha).toMeasure

theorem result_ne (ha : a ∈ Ioo (0:ℝ) 2) (F G : BC) : result A ha F G ≠ ∞ := by
  refine ne_top_of_le_ne_top (cost_ne F G) ((lintegral_mono (test_le F G)).trans ?_)
  rw [lintegral_const,measure_univ,mul_one]

theorem test_limit (ha : a ∈ Ioo (0:ℝ) 2) (F G : BC) :
    Tendsto (fun n => total A a n (testPair F G)) atTop (𝓝 (peakMass A ha * result A ha F G)) := by
  have ht := total_limit A ha (testPair_cont F G) (cost_ne F G) (test_le F G)
  rw [← centered_scale,lintegral_smul_measure,smul_eq_mul] at ht
  exact ht

end Contest
end DiskDet.DiameterGreen.Grid
