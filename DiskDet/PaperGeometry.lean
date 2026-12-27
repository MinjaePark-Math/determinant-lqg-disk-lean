import DiskDet.StripMovingMarkedEmbedding

/-! Boundary support, dimension and mutual singularity in the selected chart. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Paper
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge Sobolev.Change
open Palm.MarkLimit.Block
open Strip.Radius.Fixed.Reconstruct.Moving (harmonicFamily paperConstant paperLength
  paperConstant_pos paperLength_meas harmonic_part marked_embedding uniform_embedding)
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
variable (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)

open PerimeterDimension

def boundary := (harmonicFamily A ha).map chartCircle_meas.aemeasurable

theorem boundary_eq : boundary A ha = boundaryFamily A ha := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [boundary,ProbabilityMeasure.toMeasure_map,harmonicFamily,centered,
    ProbabilityMeasure.toMeasure_map,Measure.map_map chartCircle_meas
      (centerShift_cont _ _).measurable]
  rfl

theorem geometry : ∀ᵐ z ∂(harmonicFamily A ha).toMeasure,
    (chartCircle z).toMeasure.IsOpenPosMeasure ∧
      fullMassDimension (chartCircle z).toMeasure = ENNReal.ofReal (1-a^2/4) ∧
        NoAtoms z.2.toMeasure := by
  rw [harmonicFamily,centered,ProbabilityMeasure.toMeasure_map]
  let k := Semicircle.stretch a 0
  let e : NearCritical.Chart ≃ᵐ NearCritical.Chart :=
    { toFun := centerShift a k
      invFun := fun z => (z.1 + (2 / a * Real.log k) • localCode oneImage,z.2)
      left_inv := by intro z; simp [centerShift]
      right_inv := by intro z; simp [centerShift]
      measurable_toFun := (centerShift_cont _ _).measurable
      measurable_invFun := (continuous_fst.add continuous_const).prodMk continuous_snd |>.measurable }
  rw [show centerShift a (Semicircle.stretch a 0) = e from rfl, e.measurableEmbedding.ae_map_iff]
  filter_upwards [family_geometry A ha,family_diffuse A ha] with z hz hn
  exact ⟨hz.1,hz.2,hn⟩

theorem dimension : ∀ᵐ μ ∂(boundary A ha).toMeasure,
    fullMassDimension μ.toMeasure = ENNReal.ofReal (1-a^2/4) := by
  rw [boundary_eq]
  exact family_dimension A ha

theorem separation {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 2) (hne : a ≠ b) :
    (boundary A ha).toMeasure.MutuallySingular (boundary A hb).toMeasure := by
  rw [boundary_eq,boundary_eq]
  exact family_separation A ha hb hne

end DiskDet.TripleAction.Paper
