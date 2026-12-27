import DiskDet.StripOriginalDisk

/-! Scaled perimeter, logarithmic field correction and unit mass in the disk chart. -/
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

namespace Original

open FunctionField HarmonicMass

def unscaled (a : ℝ) (μ : FiniteMeasure UniformEmbedding.Boundary) (ω : Ω) (g : Motion) :=
  ((μ.toMeasure.map rim.symm).withDensity (densityAt A a ω g)).restrict {u | regular u}

theorem scaled (ha : a ∈ Ioo (0:ℝ) 2) (ω : Ω) (g : Motion) :
    directLength A a (low ha) ω g =
      ENNReal.ofReal (1 / (2 * (2-a))) • unscaled A a (lengthLimit ha ω) ω g := by
  change (((criticalScale a • lengthLimit ha ω).toMeasure.map rim.symm).withDensity
    (densityAt A a ω g)).restrict _ = _
  rw [FiniteMeasure.toMeasure_smul,Measure.map_smul]
  change (((criticalScale a : ℝ≥0∞) • (lengthLimit ha ω).toMeasure.map rim.symm).withDensity
    (densityAt A a ω g)).restrict _ = _
  rw [withDensity_smul_measure,Measure.restrict_smul]
  rfl

theorem endpoint (ω : Ω) (g : Motion) :
    directLength A 2 high ω g = unscaled A 2 (criticalLength ω) ω g := rfl

theorem mass_eq {μ : Measure B} (h : μ univ < ∞) :
    ((finite (clip μ)).mass : ℝ) = (μ univ).toReal := by
  rw [← ENNReal.coe_toReal,FiniteMeasure.ennreal_mass,clip_spec h]

theorem unit_formula (a : ℝ) (D : Source) (x : Ω × Motion)
    (hf : directLength A a D x.1 x.2 univ < ∞) (hp : 0 < directLength A a D x.1 x.2 univ) :
    let μ := directLength A a D x.1 x.2
    let z := unit a (record (direct A a D x))
    z.1 = directField A a x.1 x.2 - (2/a * log (μ univ).toReal) • localCode oneImage ∧
      z.2.toMeasure = (μ univ)⁻¹ • μ := by
  have hn : finite (clip (directLength A a D x.1 x.2)) ≠ 0 := by
    intro h
    rw [← clip_spec hf,h,FiniteMeasure.toMeasure_zero] at hp
    exact lt_irrefl _ hp
  dsimp only [unit,record,direct]
  rw [mass_eq hf,normalized_eval _ hn,clip_spec hf]
  exact ⟨rfl,rfl⟩

theorem unit_ae (ha : 0 < a) (D : Source) (P : ProbabilityMeasure Motion)
    (hv : Valid a (records (raw A ha D P))) :
    ∀ᵐ x ∂freeSource.prod P.toMeasure,
    let μ := directLength A a D x.1 x.2
    let z := unit a (record (direct A a D x))
    z.1 = directField A a x.1 x.2 - (2/a * log (μ univ).toReal) • localCode oneImage ∧
      z.2.toMeasure = (μ univ)⁻¹ • μ :=
  (raw_finite A ha D P hv).mono fun x h => unit_formula A a D x h.1 h.2

end Original
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
