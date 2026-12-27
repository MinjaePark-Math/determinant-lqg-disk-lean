import DiskDet.StripMovingPath

/-! Representing horizontal translations by disk automorphisms in the three-point action. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge CriticalLength
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open scoped BoundedContinuousFunction
namespace Radius
variable {W : Type*} [MeasurableSpace W]

namespace Fixed
open Semicircle Real DiameterGreen DiameterGreen.Grid DiameterGreen.Sampling
variable (A : SmoothBasis) {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

open FullField

namespace Reconstruct

namespace Moving

open HarmonicMass
local notation "Pstd" => Loops.coordinateLaw 1
variable (c : Sobolev.Chart)

open scoped ComplexConjugate

theorem unit_rotation (b : ℝ) : (dilation b).u = 1 := by
  have he : apex 0 (exp b) + Complex.I ≠ 0 :=
    Semicircle.den (by rw [apex_im]; exact (exp_pos b).le)
  change -conj (apex 0 (exp b) + Complex.I) / (apex 0 (exp b) + Complex.I) = 1
  rw [div_eq_iff he,one_mul]
  simp [apex,-Complex.ofReal_exp,add_comm]

theorem realizes (t : Triple) (b : ℝ) :
    ∃ g : Triple, ∀ z, ‖z‖ ≤ 1 → normalize t g z = (dilation b).act z := by
  let u := -(dilation b).a
  have hu : ‖u‖ < 1 := (norm_neg _).trans_lt (dilation b).ha
  obtain ⟨g,hg⟩ := translation t hu
  refine ⟨g,fun z hz => ?_⟩
  rw [← hg z hz,Sobolev.Chart.act,HarmonicKernel.automorphism,unit_rotation]
  simp [UniformEmbedding.diskMap,u,sub_eq_add_neg]

def image (t : Triple) (b : ℝ) := (realizes t b).choose

theorem image_eq (t : Triple) (b : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    normalize t (image t b) z = (dilation b).act z :=
  (realizes t b).choose_spec z hz

theorem inverse_eq (t : Triple) (b : ℝ) {z : ℂ} (hz : z ∈ Sobolev.D) :
    normalize (image t b) t z = (dilation b).inv.act z := by
  apply chart_inj t (image t b) (mem_ball_zero_iff.mp (auto_map _ _ hz)).le
    (mem_ball_zero_iff.mp ((dilation b).inv.interior hz)).le
  rw [normalize_inverse _ _ (mem_ball_zero_iff.mp hz).le,
    image_eq t b (mem_ball_zero_iff.mp ((dilation b).inv.interior hz)).le,
    (dilation b).right hz]

theorem density_eq (t : Triple) (b : ℝ) (f : Test) :
    densityTest (image t b) t f = (dilation b).pushTest f := by
  apply tests_ext
  intro z hz
  have he : normalize (image t b) t =ᶠ[𝓝 z] (dilation b).inv.act :=
    (Metric.isOpen_ball.eventually_mem hz).mono fun _ hw => inverse_eq t b hw
  rw [density_eval _ _ _ hz,Sobolev.Chart.push_eq _ _ hz,he.deriv_eq,he.eq_of_nhds]

theorem dual_eq (t : Triple) (b : ℝ) (u : H0) :
    pull (image t b) t (localCode u) = localCode ((dilation b).dual u) := by
  apply dual_ext
  intro f
  rw [pull_read,localRead_code,localRead_code,density_eq,Sobolev.Chart.read_dual]

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
