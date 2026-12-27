import DiskDet.StripMovingTwoPoles

/-! The full perimeter is finite and positive in the centered construction at every subcritical charge. -/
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

variable (ha : a ∈ Ioo (0:ℝ) 2)

def emptyEvent := {x : Pair | (finite x.2).mass = 0}

theorem empty_meas : MeasurableSet emptyEvent := by
  have h : Continuous (fun x : Pair => finite x.2) := continuous_snd
  exact (isClosed_singleton.preimage (FiniteMeasure.continuous_mass.comp h)).measurableSet

def emptyTest := emptyEvent.indicator (fun _ => (1:ℝ≥0∞))

theorem emptyTest_meas : Measurable emptyTest :=
  measurable_const.indicator empty_meas

theorem mass_shift (a : ℝ) (t : Triple) (b c : ℝ) (x : Pair) :
    (finite (shiftDisk a t b (verticalDisk a c x)).2).mass =
      (exp (a/2*c)).toNNReal * (finite x.2).mass := by
  rw [shiftDisk,push_mass]
  change ((exp (a/2*c)).toNNReal • finite x.2).mass = _
  rw [← ENNReal.coe_inj,ENNReal.coe_mul,FiniteMeasure.ennreal_mass,FiniteMeasure.ennreal_mass,
    FiniteMeasure.toMeasure_smul]
  rfl

theorem empty_shift (a : ℝ) (t : Triple) (b c : ℝ) (x : Pair) :
    emptyTest (shiftDisk a t b (verticalDisk a c x)) = emptyTest x := by
  have he : shiftDisk a t b (verticalDisk a c x) ∈ emptyEvent ↔ x ∈ emptyEvent := by
    simp only [emptyEvent,mem_setOf_eq,mass_shift,mul_eq_zero,
      (toNNReal_pos.mpr (exp_pos _)).ne',false_or]
  by_cases h : x ∈ emptyEvent
  · rw [emptyTest,indicator_of_mem (he.mpr h),indicator_of_mem h]
  rw [emptyTest,indicator_of_notMem (mt he.mp h),indicator_of_notMem h]

theorem empty_poles :
    (∫⁻ z, emptyTest (truncate (polePair A ha z)) ∂infinite a) = 0 := by
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (lintegral_zero)
  filter_upwards [first_ae a (pole_mass ha)] with z hz
  apply indicator_of_notMem
  intro he
  change (finite (clip (twoLength ha z))).mass = 0 at he
  obtain ⟨hp,hf⟩ := hz z.2
  change 0 < twoLength ha z univ at hp
  rw [← clip_spec (μ := twoLength ha z) hf,← FiniteMeasure.ennreal_mass,he,
    ENNReal.coe_zero] at hp
  exact lt_irrefl _ hp

theorem volume_nonzero : (volume : Measure ℝ) univ ≠ 0 := by
  intro h
  have hh := measure_mono_null (subset_univ (Icc (0:ℝ) 1)) h
  norm_num [Real.volume_Icc] at hh

theorem mass_constant (a : ℝ) : constantMeasure a univ ≠ 0 := by
  have hv : (volume : Measure ℝ) ≪ constantMeasure a :=
    withDensity_absolutelyContinuous' (by fun_prop)
      (ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  exact fun h => volume_nonzero (hv h)

theorem nonzero : ∀ᵐ x ∂(assembled A a (low ha)).toMeasure, finite x.2 ≠ 0 := by
  have h := whole_orbit A ha target emptyTest_meas
  simp_rw [empty_shift] at h
  rw [empty_poles,lintegral_const,lintegral_const] at h
  have he := (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
    (peakMass_ne A ha))).resolve_right volume_nonzero)).resolve_right
      (mass_constant (drift a))
  filter_upwards [(lintegral_eq_zero_iff emptyTest_meas).mp he] with x hx
  apply (finite x.2).mass_nonzero_iff.mp
  intro h0
  rw [emptyTest,indicator_of_mem (show x ∈ emptyEvent from h0)] at hx
  exact one_ne_zero hx

theorem raw_nonzero {P : ProbabilityMeasure Motion} (hp : Original.Conditioned A ha P) :
    ∀ᵐ x ∂(Original.raw A ha.1 (low ha) P).toMeasure, finite x.2 ≠ 0 := by
  rw [Original.raw_eq A _ _ (Original.conditioned_unique A ha hp)]
  exact nonzero A ha

theorem original_mass {P : ProbabilityMeasure Motion} (hp : Original.Conditioned A ha P) :
    ∀ᵐ x ∂freeSource.prod P.toMeasure,
      0 < Original.directLength A a (low ha) x.1 x.2 univ ∧
      Original.directLength A a (low ha) x.1 x.2 univ < ∞ := by
  have h := raw_nonzero A ha hp
  rw [Original.raw,ProbabilityMeasure.coe_mk] at h
  filter_upwards [ae_of_ae_map (Original.direct_meas A ha.1 (low ha)).aemeasurable h] with x hx
  let μ := Original.directLength A a (low ha) x.1 x.2
  change finite (clip μ) ≠ 0 at hx
  have hf : μ univ < ∞ := by
    by_contra hn
    rw [clip,dif_neg hn] at hx
    exact hx rfl
  refine ⟨?_,hf⟩
  change 0 < μ univ
  rw [← clip_spec hf,← FiniteMeasure.ennreal_mass]
  exact ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((finite _).mass_nonzero_iff.mpr hx))

theorem normalization {P : ProbabilityMeasure Motion} (hp : Original.Conditioned A ha P) :
    ∀ᵐ x ∂freeSource.prod P.toMeasure,
    let μ := Original.directLength A a (low ha) x.1 x.2
    let z := unit a (record (Original.direct A a (low ha) x))
    z.1 = Original.directField A a x.1 x.2 - (2/a * log (μ univ).toReal) • localCode oneImage ∧
      z.2.toMeasure = (μ univ)⁻¹ • μ :=
  (original_mass A ha hp).mono fun x h => Original.unit_formula A a _ x h.2 h.1

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
