import DiskDet.PositiveScalar
import DiskDet.RadialVersion

/-! # The Gaussian radial observation in the positive scalar restriction -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open HarmonicMass HalfPlane
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] prob_std

variable (c : Chart) {ι : Type} [Fintype ι]

open UniformEmbedding ProbabilityTheory

theorem reading_law (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (w : D) :
    (positive B p q).map (fun h => reading B q h w) =
      gaussianReal 0 (K w w).toNNReal := by
  have hm : Measurable (fun h => reading B q h w) := by
    let F : H0 → H0 × D := fun h => (h,w)
    have hm : Measurable F := measurable_id.prodMk measurable_const
    change Measurable (Function.uncurry (reading B q) ∘ F)
    exact (measurable_reading B q).comp hm
  have hw := mem_ball_zero_iff.mp w.property
  rw [← (positive_law B hp hq).map_eq,Measure.map_map hm (measurable_assemble p q),
    ← field_gaussian hw]
  have h : (fun x => field x w) ∘ (fun s : SampleSpace => s.2.1) =ᵐ[positiveSamples B q]
      (fun h => reading B q h w) ∘ assemble p q :=
    by
      have he : ∀ᵐ z ∂positiveSamples B q, ∀ w : D,
          reading B q (assemble p q z) w = field z.2.1 w :=
        (positive_ac B q).ae_le (reading_samples B p hq)
      filter_upwards [he] with x hx
      exact (hx w).symm
  rw [Measure.map_congr h.symm]
  have he := (positive_coords B hq).map_eq
  have hf : AEMeasurable (fun x => field x w) ((positiveSamples B q).map (fun s => s.2.1)) := by
    rw [he]
    exact (point_memLp hw).aemeasurable
  rw [← hf.map_map_of_aemeasurable (positive_coords B hq).measurable.aemeasurable,he]

theorem radial_variance {r s : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hs : 1 - r^2 = Real.exp (-s)) (z : Boundary) :
    K (radialPoint r z) (radialPoint r z) = 2*s := by
  rw [diagonal (mem_ball_zero_iff.mp (radialPoint r z).property),radialPoint_eq hr hr',
    radius hr,hs,Real.log_exp]
  ring

theorem radial_gaussian (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {r s : ℝ} (hr : 0 < r) (hr' : r < 1) (hs : 1 - r^2 = Real.exp (-s)) (z : Boundary) :
    (positive B p q).map (fun h => radial B q r h z) = gaussianReal 0 (2 * s).toNNReal := by
  rw [← radial_variance hr hr' hs z]
  exact reading_law B hp hq _

end Chart
end DiskDet.Sobolev

