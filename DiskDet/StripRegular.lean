import DiskDet.StripDilation
import DiskDet.StripLine
import DiskDet.StripHalfBands

/-! Scale-invariant regularizations of the lateral mass in line coordinates. -/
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

def fieldDiff (r : ℝ) (p : Ω × ℝ) :=
  jointAverage A r (p.2,p.1) - (fullMean A 0 1 p.1 + path A p.1 (log |p.2|))

theorem fieldDiff_meas (hr : 0 < r) : Measurable (fieldDiff A r) := by
  have h : Measurable (fun p : Ω × ℝ => path A p.1 (log |p.2|)) :=
    (show Continuous (fun z : Motion × ℝ => z.1 z.2) from
      continuous_fst.eval continuous_snd).measurable.comp
        (((path_meas A).comp measurable_fst).prodMk measurable_snd.abs.log)
  exact ((jointAverage_meas A hr).comp measurable_swap).sub
    (((full_meas A 0 1).comp measurable_fst).add h)

theorem fieldDiff_ae (hr : 0 < r) {x : ℝ} (hx : x ≠ 0) :
    (fun ω => fieldDiff A r (ω,x)) =ᵐ[freeSource] difference A x r := by
  filter_upwards [jointAverage_ae A x hr,modification A (log |x|)] with ω h k
  change path A ω (log |x|) = _ at k
  simp only [fieldDiff,h,k,DiameterGreen.radial,meanAt,Pi.sub_apply,exp_zero,
    exp_log (abs_pos.mpr hx),difference]
  ring

def profile (a r x y : ℝ) :=
  (criticalScale a : ℝ≥0∞) *
    ENNReal.ofReal (exp (a^2/4 * log r - (1+a^2/4)*log |x| + a/2*y))

theorem profile_scale (a : ℝ) (hr : 0 < r) (hb : 0 < b) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    ENNReal.ofReal b * profile a (b*r) (b*x) y = profile a r x y := by
  rw [profile,profile,mul_left_comm,← ENNReal.ofReal_mul hb.le]
  congr 2
  rw [abs_mul,abs_of_pos hb,log_mul hb.ne' hr.ne',
    log_mul hb.ne' (abs_ne_zero.mpr hx)]
  conv_lhs => lhs; rw [← exp_log hb]
  rw [← exp_add]
  congr 1
  ring

def raw (a r : ℝ) (D : Set ℝ) (p : Ω × ℝ) :=
  D.indicator (fun x => profile a r x (fieldDiff A r p)) p.2

theorem raw_meas (a : ℝ) (hr : 0 < r) {D : Set ℝ} (hd : MeasurableSet D) :
    Measurable (raw A a r D) := by
  have hh : Measurable (fun p : Ω × ℝ => profile a r p.2 (fieldDiff A r p)) :=
    measurable_const.mul ((measurable_const.sub
      (measurable_const.mul measurable_snd.abs.log)).add
        (measurable_const.mul (fieldDiff_meas A hr))).exp.ennreal_ofReal
  have he : raw A a r D = (Prod.snd ⁻¹' D).indicator
      (fun p : Ω × ℝ => profile a r p.2 (fieldDiff A r p)) := by
    funext p
    by_cases h : p.2 ∈ D <;> simp [raw,h]
  rw [he]
  exact hh.indicator (hd.preimage measurable_snd)

def windowMass (a r : ℝ) (D : Set ℝ) := DiameterGreen.Sampling.total volume (raw A a r D)

theorem window_meas (a : ℝ) (hr : 0 < r) {D : Set ℝ} (hd : MeasurableSet D) :
    Measurable (windowMass A a r D) := (raw_meas A a hr hd).lintegral_prod_right'

end Fixed
end Radius
end DiskDet.TripleAction.Strip
