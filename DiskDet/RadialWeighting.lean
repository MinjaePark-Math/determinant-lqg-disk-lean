import DiskDet.RadialRecord

/-! # Change of both charges for explicit subcritical radial records -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

variable (B : SmoothBasis) {a b : Charges} {ζ : ℂ}
    (ha : a.β ∈ Ioo (0:ℝ) 2) (hb : b.β ∈ Ioo (0:ℝ) 2)

def radialTilt (B : SmoothBasis) (det : (ℂ → ℝ) → ℝ) (ζ : ℂ)
    (a b : Charges) (ha : a.β ∈ Ioo (0:ℝ) 2) (hb : b.β ∈ Ioo (0:ℝ) 2) :=
  reweighted B det ζ a b (radialRecord ha).toMeasure (radialRecord hb).toMeasure
    (power a.β) (power b.β)

def radialTarget (B : SmoothBasis) (b : Charges) (hb : b.β ∈ Ioo (0:ℝ) 2) :=
  centeredDisk B b (radialRecord hb).toMeasure

/-- The centered projected laws and the weak limit for the Fourier construction. -/
def RadialConclusion (B : SmoothBasis) (b : Charges) (hb : b.β ∈ Ioo (0:ℝ) 2)
    (R : ℕ × ℕ → Measure H0) : Prop :=
  (∀ i, IsProbabilityMeasure (R i) ∧
    (R i).map (cutoffPair B i) = (radialTarget B b hb).toMeasure.map (cutoffPair B i)) ∧
  ∃ laws : ℕ × ℕ → ProbabilityMeasure H0,
    (∀ i, (laws i).toMeasure = R i) ∧ Tendsto laws atTop (𝓝 (radialTarget B b hb))

theorem radial_weighting {det : (ℂ → ℝ) → ℝ} (hdet : PolyakovAlvarez det)
    (hζ : IsPrimitiveRoot ζ 3)
    (hra : a.r = boundaryCharge a.β) (hrb : b.r = boundaryCharge b.β) :
    RadialConclusion B b hb (radialTilt B det ζ a b ha hb) :=
  change_disk B hdet (radial_admissible ha hra hζ) (radial_admissible hb hrb hζ)

/-- No spectral assumption or hypothesis about a cutoff limit enters this version. -/
theorem radial_energy_weighting (hζ : IsPrimitiveRoot ζ 3)
    (hra : a.r = boundaryCharge a.β) (hrb : b.r = boundaryCharge b.β) :
    RadialConclusion B b hb (radialTilt B energyDet ζ a b ha hb) :=
  radial_weighting B ha hb energyDet_formula hζ hra hrb

end DiskDet.Sobolev.Change

