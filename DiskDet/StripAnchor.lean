import DiskDet.StripRecut

/-! The displaced origin tilts the radial process by its value at the new origin. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)

open FullField TripleAction
local notation "Ω" => FreeSample

def anchor (b d : ℝ) (z : Ω × ℝ) :=
  (z.1,z.2 + (radial A b z.1 - d * |b|))

theorem anchor_meas (b d : ℝ) : Measurable (anchor A b d) :=
  measurable_fst.prodMk (measurable_snd.add (((radial_meas A b).comp measurable_fst).sub
    measurable_const))

theorem anchor_law (b d : ℝ) :
    (freeSource.prod (constantMeasure d)).map (anchor A b d) =
      (changeNoise (radial A b - radial A 0) d).prod (constantMeasure d) := by
  have he : variance (radial A b - radial A 0) freeSource = 2 * |b| := by
    rw [increment_variance,sub_zero]
  have hf : Measurable (HalfPlane.tilt d (2*|b|) ∘ radial A b) := by
    unfold HalfPlane.tilt
    exact ((measurable_const.mul (radial_meas A b)).sub measurable_const).exp.ennreal_ofReal
  rw [changeNoise,he,show radial A 0 = 0 from sub_self _,sub_zero]
  ext E hE
  have hg : Measurable (fun ω : Ω => constantMeasure d (Prod.mk ω ⁻¹' E)) :=
    measurable_measure_prodMk_left hE
  rw [Measure.map_apply (anchor_meas A b d) hE,
    Measure.prod_apply ((anchor_meas A b d) hE),Measure.prod_apply hE,
    lintegral_withDensity_eq_lintegral_mul _ hf hg]
  apply lintegral_congr
  intro ω
  have h := congrArg (fun ν : Measure ℝ => ν (Prod.mk ω ⁻¹' E))
    (Palm.translate d (radial A b ω - d*|b|))
  dsimp only at h
  rw [Measure.map_apply (by fun_prop) (measurable_prodMk_left hE),Measure.smul_apply,
    smul_eq_mul,show d*(radial A b ω - d*|b|) = d*radial A b ω - d^2*(2*|b|)/2 by ring] at h
  exact h

def anchored (b d : ℝ) (z : Ω × ℝ) :=
  (recut b (moved A 0 b d z.1),z.2 + (radial A b z.1 - d*|b|))

theorem anchored_meas (b d : ℝ) : Measurable (anchored A b d) :=
  ((((recut_meas b).comp (moved_meas A 0 b d)).prodMap measurable_id).comp
    (anchor_meas A b d))

theorem anchored_law (b d : ℝ) :
    (freeSource.prod (constantMeasure d)).map (anchored A b d) =
      (freeSource.map (path A)).prod (constantMeasure d) := by
  have he : (changeNoise (radial A b - radial A 0) d).map
      (recut b ∘ moved A 0 b d) = freeSource.map (path A) := by
    rw [← Measure.map_map (recut_meas b) (moved_meas A 0 b d),moved_law,
      Measure.map_map (recut_meas b) (path_meas A),recut_law]
  letI : IsProbabilityMeasure (changeNoise (radial A b - radial A 0) d) := by
    constructor
    have hu := congrArg (fun μ => μ Set.univ) he
    dsimp only at hu
    rw [Measure.map_apply ((recut_meas b).comp (moved_meas A 0 b d)) MeasurableSet.univ,
      Measure.map_apply (path_meas A) MeasurableSet.univ,preimage_univ,preimage_univ,measure_univ (μ := freeSource)] at hu
    exact hu
  have h := Measure.map_prod_map (changeNoise (radial A b - radial A 0) d) (constantMeasure d)
    ((recut_meas b).comp (moved_meas A 0 b d)) measurable_id
  rw [he,Measure.map_id,← anchor_law,Measure.map_map
    (((recut_meas b).comp (moved_meas A 0 b d)).prodMap measurable_id) (anchor_meas A b d)] at h
  exact h.symm

end DiskDet.DiameterGreen.Grid
