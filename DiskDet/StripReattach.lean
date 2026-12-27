import DiskDet.StripSupport
import DiskDet.StripTransfer
import DiskDet.SemicircleBoundary

/-! Cancellation of the removed path against the radial exponential. -/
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
open Semicircle Real
local notation "B" => BoundaryPoint
local notation "FM" => FiniteMeasure BoundaryPoint
local notation "Flow" => C(ℝ,ℝ)

namespace Projection
variable (p : Projection)
variable {a : ℝ}

theorem subcritical (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ x ∂freeSource, (∃ k, (p.lateral a (low ha)).part k x ≠ 0) ∧
      ∀ k, NoAtoms ((p.lateral a (low ha)).part k x) := by
  letI : Nonempty UniformEmbedding.Boundary := ⟨unitMark⟩
  filter_upwards [Semicircle.length_properties ha] with x hx
  have hn : lengthLimit ha x ≠ 0 := by
    intro e
    have hh := hx.1
    rw [e,FiniteMeasure.toMeasure_zero,Measure.support_zero] at hh
    exact (Set.univ_nonempty (α := UniformEmbedding.Boundary)).ne_empty hh.symm
  refine p.positive_diffuse _ _ _ (fun h =>
    scaled_nonzero hn (criticalScale_pos ha.2) (FiniteMeasure.toMeasure_injective h)) ?_
  letI := hx.2.1
  change NoAtoms ((criticalScale a : ℝ≥0∞) • (lengthLimit ha x).toMeasure)
  exact ⟨fun u => Measure.smul_absolutelyContinuous (measure_singleton u)⟩

def addBack (a : ℝ) (d : Source) (k : ℕ) (x : FreeSample) :=
  ∫⁻ u, ENNReal.ofReal (exp (a/2 * p.path x (stopped k u))) ∂(p.lateral a d).part k x

theorem agree (ha : a ∈ Ioo (0:ℝ) 2) (k : ℕ) (x : FreeSample) {u : B} (h : side k u) :
    (p.multiplierAt a k x u : ℝ≥0∞) *
      ENNReal.ofReal (exp (a/2 * p.path x (stopped k u))) =
      gauge p.basis a x * weight a u := by
  change ENNReal.ofReal (exp (-(a/2)*(fullMean p.basis 0 1 x + p.path x (stopped k u)) +
    (1+a^2/4)*log (cosh (stopped k u)))) * _ = _
  have he : a/2 * boundaryCharge a = 1 + a^2/4 := by
    unfold boundaryCharge
    field_simp [ha.1.ne']
    ring
  rw [gauge,weight,← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← exp_add,stopped_eq h,
    jac_eq (show regular u from ⟨h.1,h.2.1⟩),he]
  congr 2
  ring

theorem compare_integrals {μ ν ρ : Measure B} {f g w : B → ℝ≥0∞} {b : ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hw : Measurable w)
    (he : ν = b • μ) (hh : ρ = (μ.restrict {u | side 0 u}).withDensity f)
    (hp : ∀ u, side 0 u → f u * g u = b * w u) :
    (∫⁻ u, g u ∂ρ) = ∫⁻ u in {u | side 0 u}, w u ∂ν := by
  rw [hh,lintegral_withDensity_eq_lintegral_mul _ hf hg,he,Measure.restrict_smul,
    lintegral_smul_measure,smul_eq_mul,← lintegral_const_mul _ hw]
  exact lintegral_congr_ae ((ae_restrict_mem (side_meas 0)).mono hp)

theorem pin_scale (ha : a ∈ Ioo (0:ℝ) 2) (x : FreeSample) :
    (pinned p.basis ha x).map rim.symm =
      gauge p.basis a x • (((low ha).value x).toMeasure.map rim.symm) := by
  change (((criticalScale a : ℝ≥0∞) * gauge p.basis a x) • (lengthLimit ha x).toMeasure).map _ =
      _ • (criticalScale a • lengthLimit ha x).toMeasure.map _
  rw [FiniteMeasure.toMeasure_smul,Measure.map_smul,Measure.map_smul,
    mul_comm,mul_smul]
  rfl

theorem piece_eq (a : ℝ) (d : Source) (x : FreeSample) :
    (p.lateral a d).part 0 x = (((d.value x).toMeasure.map rim.symm).restrict
      {u | side 0 u}).withDensity (fun u => p.multiplierAt a 0 x u) := by
  rw [p.lateral_eq]
  change (band 0 (d.value x)).toMeasure.withDensity (fun u => p.multiplierAt a 0 x u) = _
  rw [band,FiniteMeasure.restrict_measure_eq,FiniteMeasure.toMeasure_map]

theorem recover (ha : a ∈ Ioo (0:ℝ) 2) (x : FreeSample) :
    p.addBack a (low ha) 0 x = center p.basis ha x := by
  have hg : Measurable (fun u => ENNReal.ofReal (exp (a/2 * p.path x (stopped 0 u)))) :=
    (measurable_const.mul ((p.path x).continuous.comp (stopped_cont 0)).measurable).exp.ennreal_ofReal
  have hf : Measurable (fun u => (p.multiplierAt a 0 x u : ℝ≥0∞)) :=
    (tilt 0 (fullMean p.basis 0 1 x) (p.path x) a).continuous.measurable.coe_nnreal_ennreal
  unfold addBack center
  exact compare_integrals (μ := (((low ha).value x).toMeasure.map rim.symm))
    (ν := (pinned p.basis ha x).map rim.symm) (ρ := (p.lateral a (low ha)).part 0 x)
    (f := fun u => (p.multiplierAt a 0 x u : ℝ≥0∞))
    (g := fun u => ENNReal.ofReal (exp (a/2 * p.path x (stopped 0 u))))
    (w := weight a) (b := gauge p.basis a x) hf hg (weight_meas a)
    (p.pin_scale ha x) (p.piece_eq a (low ha) x) (fun u hu => p.agree ha 0 x hu)

end Projection
end Fixed
end Radius
end DiskDet.TripleAction.Strip
