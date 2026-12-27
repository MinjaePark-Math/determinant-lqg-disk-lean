import DiskDet.StripMovingLaw

/-! Addition of a vertical constant before or after reconstructing the joint field and length. -/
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

theorem clip_smul (k : ℝ≥0) (hk : 0 < k) (μ : Measure B) :
    clip ((k:ℝ≥0∞) • μ) = dilate k (clip μ) := by
  apply FiniteMeasure.toMeasure_injective
  change (finite (clip ((k:ℝ≥0∞) • μ))).toMeasure =
    (k • finite (clip μ)).toMeasure
  rw [FiniteMeasure.toMeasure_smul]
  by_cases h : μ univ < ∞
  · have hf : ((k:ℝ≥0∞) • μ) univ < ∞ :=
      ENNReal.mul_lt_top ENNReal.coe_lt_top h
    rw [clip_spec hf,clip_spec h]
    rfl
  have hh : ¬ ((k:ℝ≥0∞) • μ) univ < ∞ := by
    rw [Measure.smul_apply,smul_eq_mul,(top_unique (not_lt.mp h)),
      ENNReal.mul_top (ENNReal.coe_pos.mpr hk).ne']
    exact lt_irrefl _
  rw [clip,clip,dif_neg h,dif_neg hh]
  change (0 : Measure B) = (k:ℝ≥0∞) • (0 : Measure B)
  rw [smul_zero]

theorem raise_piece (a c : ℝ) (y : Data) (g : Motion) (k : ℕ) :
    piece a k (y,raisePath g c) = Palm.stretch a c • piece a k (y,g) := by
  rw [piece,piece,← withDensity_smul' _ _ (show Palm.stretch a c ≠ ∞ from ENNReal.ofReal_ne_top)]
  congr 1
  funext u
  change ENNReal.ofReal (exp (a/2 * (g (stopped k u) + c))) =
    ENNReal.ofReal (exp (a/2*c)) * ENNReal.ofReal (exp (a/2 * g (stopped k u)))
  rw [mul_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le,mul_comm]

theorem raise_length (a c : ℝ) (y : Data) (g : Motion) :
    length a (y,raisePath g c) = Palm.stretch a c • length a (y,g) := by
  ext s hs
  simp only [length,Measure.sum_apply _ hs,raise_piece,Measure.smul_apply,
    smul_eq_mul,ENNReal.tsum_mul_left]

theorem raise_height (a c : ℝ) (g : Motion) :
    Reconstruct.height a (raisePath g c) =
      Reconstruct.height a g + c • localCode oneImage := by
  apply dual_ext
  intro f
  have hc : ContinuousOn (fun z => g (time z) + boundaryCharge a * Radius.jac z)
      Sobolev.D := continuousOn_iff_continuous_restrict.mpr
        ((g.continuous.comp clock_cont).add (continuous_const.mul jac_cont))
  have hi := Sobolev.Chart.test_integrable hc f
  have hj := (Sobolev.Chart.test_integrable (continuousOn_const (c := (1:ℝ))) f).const_mul c
  rw [height_read,map_add,height_read,map_smul,smul_eq_mul,localRead_code,oneImage,read_plane,
    ← integral_const_mul,← integral_add hi hj]
  apply setIntegral_congr_fun measurableSet_ball
  intro z _
  simp only [raisePath,ContinuousMap.coe_mk]
  ring

def verticalDisk (a c : ℝ) (x : Pair) : Pair :=
  (x.1 + c • localCode oneImage,dilate (exp (a/2*c)).toNNReal x.2)

theorem vertical_meas (a : ℝ) :
    Measurable (fun z : Pair × ℝ => verticalDisk a z.2 z.1) := by
  have hh : Continuous (fun z : Pair × ℝ => (exp (a/2*z.2)).toNNReal) := by fun_prop
  exact (measurable_fst.fst.add (measurable_snd.smul measurable_const)).prodMk
    (dilation_cont.comp (hh.prodMk continuous_fst.snd)).measurable

theorem raise_output (a c : ℝ) (y : Data) (g : Motion) :
    output a (y,raisePath g c) = verticalDisk a c (output a (y,g)) := by
  refine Prod.ext ?_ ?_
  · change y.1 + Reconstruct.height a (raisePath g c) = y.1 + Reconstruct.height a g + _
    rw [raise_height,add_assoc]
  change clip (length a (y,raisePath g c)) = _
  rw [raise_length]
  exact clip_smul _ (toNNReal_pos.mpr (exp_pos _)) _

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
