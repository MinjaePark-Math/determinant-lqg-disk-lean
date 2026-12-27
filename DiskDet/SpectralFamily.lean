import DiskDet.PalmLawBulk
import DiskDet.DiskAnomalyWeighting
import DiskDet.ChartIdentification

/-! # Spectral weighting for the full interval of boundary exponents

The radial chart includes the critical limit at two. First identify the law
obtained by drawing fresh marks. The spectral anomaly then converts the
energy calculation to the determinant ratio pointwise, before normalizing.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Palm.MarkLimit.Block
open Sobolev Sobolev.DirichletHeat ModeChange Sobolev.Change
open MobiusChart CriticalLocalization PerimeterDraw UniformEmbedding NearCritical
open SubcriticalRadial ModeChange.Subcritical SequenceLaw ModeChange.TranslationTail
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable (A : SmoothBasis) {a b p q : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)
  (hb : b ∈ Ioc (0:ℝ) 2)

theorem lengthFamily_meas : Measurable (lengthFamily A ha) := by
  unfold lengthFamily
  split
  · exact radialJ_meas _ _
  · exact criticalJ_meas _

theorem family_resampling :
    representative target (weyl_meas target) a (unitFamily A ha) = unitFamily A ha :=
  marked_chart_resampling target ha.1 (family_positive A ha) (family_harmonic A ha)
    (family_diffuse A ha) (lengthFamily_meas A ha) (family_law A ha).1

theorem spectral_fixed_bulk (L : ℝ≥0) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    let P := fun n => pairLaw A (scaled (globalFamily A ha) a L) n p q
    (∀ n, (P n).toMeasure = (qDisk A (globalFamily A ha) p a L).toMeasure.withDensity
      (perimeterWeight A spectralRatio n p q)) ∧
    (∀ n, (P n).toMeasure.map Prod.snd =
      (globalFamily A ha).toMeasure.map (dilate L ∘ Prod.snd)) ∧
    Tendsto P atTop (𝓝 (qDisk A (globalFamily A ha) q a L)) :=
  fixed_perimeter A spectral_anomaly (global_harmonic A ha) a L hp hq

variable (hp : 0 < p) (hq : 0 < q)

def spectralWeight (i : ℕ × ℕ) :=
  Change.density A spectralRatio (MobiusChart.second target) (parameters hp ha.1)
    (parameters hq hb.1) (familyModes A ha).toMeasure (familyModes A hb).toMeasure
    (4/a^2-2) (4/b^2-2) i ∘ diskRead A

theorem spectralWeight_eq (i : ℕ × ℕ) :
    spectralWeight A ha hb hp hq i = diskWeight A ha hb hp hq i := by
  unfold spectralWeight diskWeight familyWeight
  rw [Change.density_eq A spectral_anomaly (family_data A ha hp) (family_data A hb hq),
    Change.density_eq A energyDet_formula (family_data A ha hp) (family_data A hb hq)]

def spectralTilt (L : ℝ≥0) (i : ℕ × ℕ) :=
  let μ := (diskPairLaw A ha p L).toMeasure
  μ.withDensity (DiskDet.Boundary.normalize μ (spectralWeight A ha hb hp hq i))

theorem spectralTilt_eq (L : ℝ≥0) :
    spectralTilt A ha hb hp hq L = diskTilt A ha hb hp hq L := by
  funext i
  unfold spectralTilt diskTilt
  rw [spectralWeight_eq]

theorem spectral_normalization (L : ℝ≥0) (i : ℕ × ℕ) :
    (∫⁻ z, spectralWeight A ha hb hp hq i z ∂(diskPairLaw A ha p L).toMeasure) =
      (ENNReal.ofReal (ModeChange.factor (parameters hp ha.1) (parameters hq hb.1)
        i.1 (2*i.2)))⁻¹ := by
  rw [spectralWeight_eq]
  exact disk_factor A ha hb hp hq L i

/-- At every pair of cutoffs the retained coordinates have exactly the target
law. The weak limit is for the centered field, at arbitrary relative rates. -/
theorem spectral_passage (L K : ℝ≥0) :
    (∀ i, IsProbabilityMeasure (spectralTilt A ha hb hp hq L i) ∧
      (spectralTilt A ha hb hp hq L i).map (diskHeads A i) =
        (diskPairLaw A hb q K).toMeasure.map (diskHeads A i)) ∧
    ∃ laws : ℕ × ℕ → ProbabilityMeasure H0,
      (∀ i, (laws i).toMeasure = (spectralTilt A ha hb hp hq L i).map (diskRead A)) ∧
      Tendsto laws atTop (𝓝 ((diskPairLaw A hb q K).map (diskRead_meas A).aemeasurable)) := by
  rw [spectralTilt_eq]
  exact diskTilt_passage A ha hb hp hq L K

/-- Retaining the original length in the joint record distinguishes the
two laws at every finite cutoff when either charge differs. -/
theorem spectral_separation (hne : p ≠ q ∨ a ≠ b) (i : ℕ × ℕ) :
    (spectralTilt A ha hb hp hq 1 i).MutuallySingular (diskPairLaw A hb q 1).toMeasure := by
  rw [spectralTilt_eq]
  exact full_separation A ha hb hp hq hne i

end DiskDet.TripleAction.Palm.MarkLimit.Block
