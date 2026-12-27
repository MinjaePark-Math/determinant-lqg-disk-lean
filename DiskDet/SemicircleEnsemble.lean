import DiskDet.SemicircleSampling

/-! # Joint perimeter weighting of the sampled semicircle pair

This uses the explicit Dirichlet energy weight. The spectral identity and
the equivalence with independent definitions of quantum disks remain separate.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart Sobolev.Change Barrier DiskInsertions
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => FreeSample
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

variable {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2) (B : SmoothBasis) (L : ℝ≥0)

def lengthEnsemble (ha : a ∈ Ioo (0:ℝ) 2) : Ensemble :=
  (ThreePoint.ensemble ha).map (adjust_meas a).aemeasurable

theorem pair_preserving :
    MeasurePreserving (markedPair ha) (tiltedSource ha) (lengthEnsemble ha).toMeasure := by
  refine ⟨markedPair_meas ha,?_⟩
  rw [lengthEnsemble,ProbabilityMeasure.toMeasure_map,markedPair_law]

theorem ensemble_harmonic : ∀ᵐ p ∂(lengthEnsemble ha).toMeasure, WeakHarmonic p.1 := by
  rw [← (pair_preserving ha).map_eq]
  exact (ae_map_iff (p := fun z : DiskPair => WeakHarmonic z.1) (markedPair_meas ha).aemeasurable
    (isClosed_weakHarmonic.preimage continuous_fst).measurableSet).mpr (markedPair_harmonic ha)

theorem pair_bulk_law :
    MeasurePreserving (fun ω => (markedPair ha ω,freeBulk B ω)) (tiltedSource ha)
      ((lengthEnsemble ha).toMeasure.prod (gaussianLaw B.e).toMeasure) := by
  have hg : MeasurePreserving (Readout.field id (bulk B.e)) Pstd (gaussianLaw B.e).toMeasure := by
    refine ⟨Readout.measurable_field _ _, ?_⟩
    change (Pstd).map _ = (SequenceLaw.source 1).map _
    rw [TwoCharge.standard_source]
  have hh : MeasurePreserving (adjust a ∘ ThreePoint.sample ha) (ThreePoint.source ha)
      (lengthEnsemble ha).toMeasure := by
    refine ⟨(adjust_meas a).comp (ThreePoint.sample_meas ha),?_⟩
    rw [lengthEnsemble,ProbabilityMeasure.toMeasure_map,← Measure.map_map (adjust_meas a)
      (ThreePoint.sample_meas ha)]
    rfl
  rw [tiltedSource_product]
  let f : Ω → DiskPair × H0 :=
    Prod.map (adjust a ∘ ThreePoint.sample ha) (Readout.field id (bulk B.e)) ∘ Prod.swap
  have hf : MeasurePreserving f ((Pstd).prod (ThreePoint.source ha))
      ((lengthEnsemble ha).toMeasure.prod (gaussianLaw B.e).toMeasure) :=
    (hh.prod hg).comp Measure.measurePreserving_swap
  have he : (fun ω => (markedPair ha ω,freeBulk B ω)) = f := by funext ω; rfl
  rw [he]
  exact hf

def produce (p : ℝ) (ω : Ω) :=
  addGaussian p (background a L (markedPair ha ω),freeBulk B ω)

theorem produce_preserving (p : ℝ) :
    MeasurePreserving (produce ha B L p) (tiltedSource ha)
      (qDisk B (lengthEnsemble ha) p a L).toMeasure := by
  have ht : MeasurePreserving (background a L) (lengthEnsemble ha).toMeasure
      (scaled (lengthEnsemble ha) a L).toMeasure :=
    ⟨(background_continuous a L).measurable,by rw [scaled,ProbabilityMeasure.toMeasure_map]⟩
  have hp : MeasurePreserving (addGaussian p)
      ((scaled (lengthEnsemble ha) a L).toMeasure.prod (gaussianLaw B.e).toMeasure)
      (qDisk B (lengthEnsemble ha) p a L).toMeasure :=
    ⟨(continuous_addGaussian p).measurable,by
      rw [qDisk,jointLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]⟩
  exact hp.comp ((ht.prod (MeasurePreserving.id _)).comp (pair_bulk_law ha B))

theorem produce_exact (p : ℝ) :
    ∀ᵐ ω ∂tiltedSource ha,
      (produce ha B L p ω).1 =
        (1 / ModeChange.boundaryCharge a) • (freeHarmonic ω + a • logField +
          (2/a * (Real.log L - Real.log (perimeter ha ω).toReal)) • oneImage) +
          (1/p) • freeBulk B ω ∧
      ThreePoint.underlying (produce ha B L p ω).2 =
        (L : ℝ≥0∞) • (unit (marked ha ω)).map Shift.rim := by
  filter_upwards [markedPair_exact ha] with ω h
  constructor
  · simp only [produce,addGaussian,background,h.1,mul_sub,sub_smul]
    congr 2
    abel
  · change (L : ℝ≥0∞) • ThreePoint.underlying (markedPair ha ω).2 = _
    rw [h.2]

/-- The energy-weighted law and the retained perimeter are expressed as
pushforwards of the explicitly tilted, coupled Gaussian sample. -/
theorem sampled_energy {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    let P := fun n => pairLaw B (scaled (lengthEnsemble ha) a L) n p q
    (∀ n, (P n).toMeasure = ((tiltedSource ha).map (produce ha B L p)).withDensity
      (perimeterWeight B energyDet n p q)) ∧
    (∀ n, (P n).toMeasure.map Prod.snd =
      (tiltedSource ha).map (fun ω => dilate L (markedPair ha ω).2)) ∧
    Tendsto P atTop (𝓝 (qDisk B (lengthEnsemble ha) q a L)) := by
  obtain ⟨he,hm,ht⟩ := fixed_perimeter B energyDet_formula (ensemble_harmonic ha) a L hp hq
  refine ⟨?_,?_,ht⟩
  · intro n
    rw [(produce_preserving ha B L p).map_eq]
    exact he n
  intro n
  have hd : Measurable (dilate L ∘ (Prod.snd : DiskPair → Perimeter)) :=
    (continuous_dilate L).measurable.comp measurable_snd
  rw [hm n,← (pair_preserving ha).map_eq,Measure.map_map hd (markedPair_meas ha)]
  rfl

end DiskDet.Semicircle
end
