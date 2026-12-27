import DiskDet.RetainedDisk
import DiskDet.CarrierMeasurability

/-! # Full support and the dimension of the radial disk perimeter -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace RadialDimension
open SequenceLaw Gaussian Translation


open ThreePoint Retained PerimeterDimension Metric

def unRim (x : Rim) : UniformEmbedding.Boundary := ⟨x.val,mem_sphere_zero_iff_norm.mp x.property⟩

def rimEquiv : UniformEmbedding.Boundary ≃ᵐ Rim where
  toFun := rim
  invFun := unRim
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := rim_meas
  measurable_invFun := (show Continuous unRim from continuous_subtype_val.subtype_mk _).measurable

theorem rim_dimension (μ : Measure UniformEmbedding.Boundary) :
    fullMassDimension (μ.map rim) = fullMassDimension μ := by
  have h : Isometry rimEquiv := fun _ _ => rfl
  have k : Isometry rimEquiv.symm := fun _ _ => rfl
  exact dimension_map_biLipschitz μ rimEquiv h.lipschitz k.lipschitz

variable {β γ : ℝ} (h : β ∈ Ioo (0:ℝ) 2) (g : γ ∈ Ioo (0:ℝ) 2)

def value (β : ℝ) := ENNReal.ofReal (1 - β^2/4)
def unitLaw := (radialRecord h).toMeasure.map Prod.snd

theorem draw_dimension : ∀ᵐ x ∂ThreePoint.source h,
    fullMassDimension (draw h x).2.toMeasure = value β := by
  obtain ⟨s,hs,hl⟩ := circle_subseq h
  have hn := no_atoms_of_weak_limit h.1 h.2 hs.tendsto_atTop hl
  have hd := Thick.exact_dimension h.1 h.2 hs.tendsto_atTop (circle_meas h) hl (circle_support h)
  filter_upwards [sample_length h,(source_ac h).ae_le (circle_support h),
    (source_ac h).ae_le hn,(source_ac h).ae_le (circle_perimeter h),(source_ac h).ae_le hd]
    with x hx hf ha hp hv
  let μ : Measure UniformEmbedding.Boundary := circle h x
  letI : NoAtoms μ := ha
  letI : IsFiniteMeasure (Insert.rawLength β μ) := ⟨hp.2⟩
  rw [hx,rim_dimension]
  exact (Insert.length_properties β μ hf inferInstance).2.2.2.2.2.trans hv

theorem unit_dimension :
    ∀ᵐ ν ∂unitLaw h, fullMassDimension ν.toMeasure = value β := by
  rw [unitLaw,← sampled h,Measure.map_map measurable_snd (draw_meas h)]
  exact (ae_map_iff (measurable_snd.comp (draw_meas h)).aemeasurable
    ((measurableSet_singleton (value β)).preimage measurable_fullMassDimension)).mpr (draw_dimension h)

theorem unit_full :
    ∀ᵐ ν ∂unitLaw h, ν.toMeasure.IsOpenPosMeasure :=
  (ae_map_iff measurable_snd.aemeasurable
    (full_meas (ν := fun v : ProbabilityMeasure Rim => v.toMeasure) measurable_subtype_coe)).mpr (radial_full h)

theorem unit_singular (hne : β ≠ γ) :
    (unitLaw h).MutuallySingular (unitLaw g) := by
  refine singular_of_fullMassDimension ?_ (unit_dimension h) (unit_dimension g)
  intro he
  have h₁ : 0 ≤ 1 - β^2/4 := by nlinarith [h.1,h.2]
  have h₂ : 0 ≤ 1 - γ^2/4 := by nlinarith [g.1,g.2]
  have he' := congrArg ENNReal.toReal he
  rw [value,value,ENNReal.toReal_ofReal h₁,ENNReal.toReal_ofReal h₂] at he'
  exact hne (sub_eq_zero.mp ((mul_eq_zero.mp (show (β-γ)*(β+γ)=0 by nlinarith)).resolve_right (add_pos h.1 g.1).ne'))

end RadialDimension

end DiskDet.Sobolev.Change

