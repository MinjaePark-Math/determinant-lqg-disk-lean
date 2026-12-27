import DiskDet.RadialVersion
import DiskDet.BoundaryAction

/-! # The shift of the recovered scalar under a disk automorphism -/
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

open UniformEmbedding

def centerPoint : D := ⟨c.act 0,c.interior zeroPoint.property⟩

theorem new_constant (B : SmoothBasis) (p : ℝ) {q : ℝ} (hq : 0 < q) :
    ∀ᵐ z ∂samples B q,
      constantPart B (c.weyl (assemble p q z)) = (c.newScalar q z.2).2 := by
  have hg := (c.bulk_invariant B).quasiMeasurePreserving.ae (good_ae B p)
  have hx := ((c.corrected_path q).and (c.corrected_weak q)).and c.scalar_ae
  unfold samples
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hg,
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hx)] with z h hz
  have he : c.weyl (assemble p q z) = p⁻¹ • c.dual z.1 + c.correctedConstant q (c.newScalar q z.2) := by
    change c.weyl (p⁻¹ • z.1 + harmonicConstant q z.2) = _
    rw [← Function.comp_apply (f := c.correctedConstant q),← c.weyl_harmonic hq]
    simp only [Function.comp_apply,weyl,map_add,map_smul,add_assoc]
  have hv := h.eval hz.1.2 hz.1.1.1 hz.1.1.2.1 q (c.newScalar q z.2).2 zeroPoint
  rw [he,constantPart]
  refine hv.trans ?_
  change q⁻¹ * (field z.2.1 (c.act 0) - c.scalar z.2.1 + q * K 0 c.a) + _ = _
  rw [hz.2]
  simp [K]

theorem constant_change (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∀ᵐ h ∂diskLaw B p q,
      constantPart B (c.weyl h) =
        constantPart B h + reading B q h c.centerPoint / q - K c.a c.a / 2 := by
  have hr : Measurable (fun h => reading B q h c.centerPoint) := by
    let F : H0 → H0 × D := fun h => (h,c.centerPoint)
    have hm : Measurable F := measurable_id.prodMk measurable_const
    change Measurable (Function.uncurry (reading B q) ∘ F)
    exact (measurable_reading B q).comp hm
  have hs := measurableSet_eq_fun ((measurable_constantPart B).comp c.measurable_weyl)
    (((measurable_constantPart B).add (hr.div_const q)).sub
      (measurable_const (a := K c.a c.a / 2)))
  rw [← (assemble_law B hp hq).map_eq]
  apply (ae_map_iff (measurable_assemble p q).aemeasurable hs).mpr
  unfold samples
  filter_upwards [c.new_constant B p hq,sample_constant B p q,reading_samples B p hq,
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae c.scalar_ae)]
      with z hn hu he hx
  change constantPart B (c.weyl (assemble p q z)) =
    constantPart B (assemble p q z) + reading B q (assemble p q z) c.centerPoint / q - K c.a c.a / 2
  rw [hn,hu,he]
  simp only [newScalar,hx,centerPoint,neg_div,sub_neg_eq_add]

theorem rotation_constant (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (u : ℂ) (hu : ‖u‖ = 1) :
    ∀ᵐ h ∂diskLaw B p q, constantPart B ((rotate u hu).weyl h) = constantPart B h := by
  rw [← (assemble_law B hp hq).map_eq]
  have hm := measurableSet_eq_fun ((measurable_constantPart B).comp (rotate u hu).measurable_weyl)
    (measurable_constantPart B)
  apply (ae_map_iff (measurable_assemble p q).aemeasurable hm).mpr
  unfold samples
  filter_upwards [(rotate u hu).new_constant B p hq,sample_constant B p q,
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (rotate u hu).scalar_ae)] with z hn he hx
  change constantPart B ((rotate u hu).weyl (assemble p q z)) = constantPart B (assemble p q z)
  rw [hn,he]
  simp only [newScalar,hx]
  simp [rotate,act,automorphism,K,field_zero]

end Chart
end DiskDet.Sobolev

