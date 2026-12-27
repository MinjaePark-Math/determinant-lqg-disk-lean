import DiskDet.StripMovingMarkedEmbedding

/-! The paper's perimeter on the common free-field sample, including the critical point. -/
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

open Semicircle
local notation "Pstd" => Loops.coordinateLaw 1
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

def freeLength (ω : FreeSample) : FiniteMeasure Boundary :=
  if hs : a < 2 then lengthLimit (show a ∈ Ioo (0:ℝ) 2 from ⟨ha.1,hs⟩) ω
  else criticalLength ω

theorem perimeter_common : ∀ᵐ ω ∂freeSource, ∀ c : ℝ,
    PerimeterDraw.length (paperLength A ha (common (boundaryCharge a) c ω.2)) =
      Palm.stretch a (boundaryCharge a*c) • (freeLength ha ω).toMeasure := by
  have hp : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
    measurePreserving_snd
  rcases ha.2.eq_or_lt with he|hl
  · subst a
    have hf := criticalJ_circle A
    rw [TwoCharge.standard_source] at hf
    filter_upwards [hp.quasiMeasurePreserving.ae hf] with ω hw c
    have hj : PerimeterDraw.length (criticalJ A (common 2 c ω.2)) =
        (multiplier 2 c : ℝ≥0∞) • (criticalCircle ω.2).toMeasure := hw c
    simp only [paperLength,Function.comp_apply,lengthFamily,dif_neg (lt_irrefl (2:ℝ)),
      show boundaryCharge 2 = 2 by norm_num [boundaryCharge],length_dilate,hj,freeLength,
      criticalLength,FiniteMeasure.toMeasure_smul]
    rw [smul_comm]
    simp only [Palm.stretch,multiplier,ENNReal.ofReal,show (2:ℝ)/2 = 1 by norm_num,one_mul]
    ext t ht
    simp [Measure.smul_apply,ENNReal.smul_def]
    rw [show (Real.exp (2*c)).toNNReal = ⟨_,(Real.exp_pos (2*c)).le⟩ by
      exact Real.toNNReal_of_nonneg (Real.exp_pos _).le]
  filter_upwards [hp.quasiMeasurePreserving.ae (Palm.radialJ_common ha.1 hl),
    radialCircle_eq_sub_limit (show a ∈ Ioo (0:ℝ) 2 from ⟨ha.1,hl⟩)] with ω hw he c
  have hj : PerimeterDraw.length (Palm.radialJ ha.1 hl (common (boundaryCharge a) c ω.2)) =
      Palm.stretch a (boundaryCharge a*c) • (sub_limit ha.1 hl ω.2).toMeasure := hw c
  simp only [paperLength,Function.comp_apply,lengthFamily,dif_pos hl,length_dilate,hj,freeLength,
    lengthLimit,he,FiniteMeasure.toMeasure_smul]
  rw [smul_comm]
  rfl

end DiskDet.TripleAction.Paper
