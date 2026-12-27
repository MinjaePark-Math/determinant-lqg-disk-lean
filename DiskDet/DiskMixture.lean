import DiskDet.DiskOrbit
import DiskDet.DiskPerimeter
import DiskDet.LocalDual

/-! # The perimeter law on actual Weyl orbits

We first prove measurability in the perimeter, using the fixed
probability space of a unit disk background and a zero-boundary GFF.
-/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

open UniformEmbedding
open scoped ENNReal NNReal
namespace Chart

def orbitLaw (B : SmoothBasis) (ρ : Ensemble) (p β L : ℝ) : Measure Disk :=
  (qDisk B ρ p β L.toNNReal).toMeasure.map (forget ∘ Prod.fst)

instance prob_orbitLaw (B : SmoothBasis) (ρ : Ensemble) (p β L : ℝ) :
    IsProbabilityMeasure (orbitLaw B ρ p β L) :=
  Measure.isProbabilityMeasure_map (measurable_forget.comp measurable_fst).aemeasurable

def diskSample (p β L : ℝ) (x : DiskPair × H0) : H0 :=
  (1 / ModeChange.boundaryCharge β) •
    (x.1.1 + (2 / β * Real.log L.toNNReal) • oneImage) + (1 / p) • x.2

theorem measurable_diskSample (p β : ℝ) : Measurable (Function.uncurry (diskSample p β)) := by
  unfold Function.uncurry diskSample
  fun_prop

theorem orbitLaw_eq (B : SmoothBasis) (ρ : Ensemble) (p β L : ℝ) :
    orbitLaw B ρ p β L =
      (ρ.toMeasure.prod (gaussianLaw B.e).toMeasure).map (forget ∘ diskSample p β L) := by
  have h := Measure.map_prod_map ρ.toMeasure (gaussianLaw B.e).toMeasure
    (background_continuous β L.toNNReal).measurable measurable_id
  rw [Measure.map_id] at h
  rw [orbitLaw,qDisk,jointLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    scaled,ProbabilityMeasure.toMeasure_map,h,
    Measure.map_map (continuous_addGaussian p).measurable
      ((background_continuous _ _).measurable.prodMap measurable_id),
    Measure.map_map (measurable_forget.comp measurable_fst)
      ((continuous_addGaussian p).measurable.comp
      ((background_continuous _ _).measurable.prodMap measurable_id))]
  rfl

theorem measurable_orbitLaw (B : SmoothBasis) (ρ : Ensemble) (p β : ℝ) :
    Measurable (orbitLaw B ρ p β) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let T := forget ∘ Function.uncurry (diskSample p β)
  have hm : Measurable T := measurable_forget.comp (measurable_diskSample p β)
  have he (L : ℝ) : orbitLaw B ρ p β L s =
      (ρ.toMeasure.prod (gaussianLaw B.e).toMeasure) (Prod.mk L ⁻¹' (T ⁻¹' s)) := by
    rw [orbitLaw_eq]
    have hL : Measurable (T ∘ Prod.mk L) := hm.comp measurable_prodMk_left
    change ((ρ.toMeasure.prod (gaussianLaw B.e).toMeasure).map (T ∘ Prod.mk L)) s = _
    exact Measure.map_apply hL hs
  simp_rw [he]
  exact measurable_measure_prodMk_left (hm hs)

theorem local_embedding : MeasurableEmbedding localCode :=
  measurable_localCode.measurableEmbedding localCode_injective

theorem local_tests {f : H0 → ℝ≥0∞} (hf : Measurable f) :
    ∃ F : LocalDual → ℝ≥0∞, Measurable F ∧ ∀ w, F (localCode w) = f w := by
  refine ⟨Function.extend localCode f (fun _ => 0),local_embedding.measurable_extend hf
    measurable_const,fun w => ?_⟩
  exact localCode_injective.extend_apply _ _ _

end Chart
end DiskDet.Sobolev

