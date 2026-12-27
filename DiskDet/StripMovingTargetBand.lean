import DiskDet.StripMovingBand

/-! Integrating the length window in the target chart against a general Gaussian test. -/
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

open Metric
local notation "U" => UniformEmbedding.Boundary
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable (ha : a ∈ Ioo (0:ℝ) 2)
local notation "V" => (ℕ → ℝ)
local notation "Record" => ((ℕ → ℝ) × Measure U)
open RadialPairMoment

def fee (a : ℝ) (k : ℝ≥0∞) := ENNReal.ofReal (k.toReal ^ (4/a^2 - 2))

theorem fee_good (a : ℝ) {k : ℝ≥0∞} (hk : 0 < k) (ht : k ≠ ∞) :
    0 < fee a k ∧ fee a k ≠ ∞ :=
  ⟨ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (ENNReal.toReal_pos hk.ne' ht) _),
    ENNReal.ofReal_ne_top⟩

theorem mapped_mass (g : Triple) (p : V × ℝ) :
    (mappedRecord ha g p).2 univ =
      Palm.stretch a p.2 * (sub_inserted ha.1 ha.2 p.1 univ) := by
  rw [mappedRecord,Measure.smul_apply,Measure.map_apply (edge_meas target g)
    MeasurableSet.univ,preimage_univ,smul_eq_mul]

theorem target_band (g : Triple) {k : ℝ≥0∞} (hk : 0 < k) (ht : k ≠ ∞)
    {f : V → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, band a (Palm.charge a) (k * (mappedRecord ha g p).2 univ) * f p.1
      ∂Palm.source (Palm.charge a)) =
    fee a k * (Palm.moment ha.1 ha.2 * ∫⁻ x, f x ∂sub_tilt ha.1 ha.2) := by
  have hm : Measurable (fun p : V × ℝ =>
      band a (Palm.charge a) (k * (mappedRecord ha g p).2 univ) * f p.1) := by
    simp_rw [mapped_mass]
    have hs : Measurable (Palm.stretch a) := by unfold Palm.stretch; fun_prop
    exact ((band_meas a _).comp (measurable_const.mul ((hs.comp measurable_snd).mul
      (((Measure.measurable_coe MeasurableSet.univ).comp
        (sub_inserted_measurable ha.1 ha.2)).comp measurable_fst)))).mul (hf.comp measurable_fst)
  rw [Palm.source,lintegral_prod _ hm.aemeasurable,sub_tilt,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_sub_bias ha.1 ha.2) hf,
    ← lintegral_const_mul' _ _ (show Palm.moment ha.1 ha.2 ≠ ∞ from ENNReal.ofReal_ne_top),
    ← lintegral_const_mul' _ _ (fee_good a hk ht).2]
  apply lintegral_congr_ae
  filter_upwards [sub_finite_positive ha.1 ha.2] with x hx
  let m := sub_inserted ha.1 ha.2 x univ
  have h : 0 < k * m := positive_product hk hx.1
  have h' : k * m ≠ ∞ := ENNReal.mul_ne_top ht hx.2.1.ne
  simp only [mapped_mass,Pi.mul_apply,mul_left_comm k (Palm.stretch a _)]
  have hd : Measurable (fun d => band a (Palm.charge a) (Palm.stretch a d * (k*m))) := by
    apply (band_meas a _).comp
    unfold Palm.stretch
    fun_prop
  rw [lintegral_mul_const _ hd,band_integral ha.1 _ h h',third_exponent ha.1,
    ← mul_assoc (Palm.moment _ _),Palm.bias_eq,ENNReal.toReal_mul,
    Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),mul_assoc]
  rfl

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
