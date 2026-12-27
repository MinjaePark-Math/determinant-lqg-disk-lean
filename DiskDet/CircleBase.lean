import DiskDet.FourierSupport

/-! # Normalized Haar measure on the boundary and the radial clock -/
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
open scoped NNReal ENNReal BoundedContinuousFunction

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

def fromCircle (z : Circle) : Boundary := ⟨z,Circle.norm_coe z⟩

theorem continuous_fromCircle : Continuous fromCircle :=
  Continuous.subtype_mk continuous_subtype_val _

def arcLaw : Measure Boundary := (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)).map fromCircle

instance prob_arc : IsProbabilityMeasure arcLaw where
  measure_univ := by
    rw [arcLaw,Measure.map_apply continuous_fromCircle.measurable MeasurableSet.univ,
      preimage_univ]
    exact Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Circle))

theorem arc_rotation (u : Boundary) : MeasurePreserving (CircleSupport.rotate u) arcLaw arcLaw := by
  let v : Circle := ⟨u.val,mem_sphere_zero_iff_norm.mpr u.property⟩
  let M := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)
  have he : CircleSupport.rotate u ∘ fromCircle = fromCircle ∘ (fun z => v*z) := by
    funext z
    exact Subtype.ext (Circle.coe_mul v z).symm
  have h := measurePreserving_mul_left M v
  refine ⟨(CircleSupport.continuous_rotate u).measurable,?_⟩
  change (M.map fromCircle).map (CircleSupport.rotate u) = M.map fromCircle
  rw [Measure.map_map (CircleSupport.continuous_rotate u).measurable continuous_fromCircle.measurable,
    he,← Measure.map_map continuous_fromCircle.measurable h.measurable,h.map_eq]

theorem time_tendsto {r : ℕ → ℝ} (hr : ∀ k, 0 < r k ∧ r k < 1)
    (h : Tendsto r atTop (𝓝 1)) : Tendsto (fun k => timeAt (r k)) atTop atTop := by
  have ht : Tendsto (fun k => 1 - (r k)^2) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun k => ?_⟩
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h.pow 2)
    · change 0 < 1 - (r k)^2
      obtain ⟨hp,hu⟩ := hr k
      nlinarith
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [(Real.tendsto_log_nhdsGT_zero.comp ht).eventually (eventually_le_atBot (-b))]
    with k hk
  exact le_neg.mpr hk

end Chart
end DiskDet.Sobolev

