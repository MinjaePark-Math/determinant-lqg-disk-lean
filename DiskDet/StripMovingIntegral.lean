import DiskDet.StripMovingHeight

/-! Disintegration of the product over the two coordinates of the maximum. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge CriticalLength
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open scoped BoundedContinuousFunction
namespace Radius
variable {W : Type*} [MeasurableSpace W]

namespace Fixed
open Semicircle Real DiameterGreen DiameterGreen.Grid DiameterGreen.Sampling
variable (A : SmoothBasis) {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

open FullField

namespace Reconstruct

namespace Moving

open HarmonicMass
local notation "Pstd" => Loops.coordinateLaw 1
variable (c : Sobolev.Chart)

abbrev Env := Data × Motion

def pathsMoved (a : ℝ) (x : Env) (p : ℝ × ℝ) :=
  output a (x.1,along p.2 (raisePath x.2 p.1))

theorem pathsMoved_meas (a : ℝ) : Measurable (Function.uncurry (pathsMoved a)) :=
  (output_meas a).comp (measurable_fst.fst.prodMk (along_joint.comp
    ((raise_meas.comp (measurable_fst.snd.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)))

theorem switch (a : ℝ) (P : Measure Data) [SFinite P] (Q : Measure Motion) [SFinite Q]
    {F : Pair → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ y, ∫⁻ g, ∫⁻ c, ∫⁻ b : ℝ, F (output a (y,along b (raisePath g c)))
      ∂volume ∂constantMeasure (drift a) ∂Q ∂P) =
    ∫⁻ b : ℝ, ∫⁻ c, ∫⁻ z, F (pathsMoved a z (c,b))
      ∂P.prod Q ∂constantMeasure (drift a) ∂volume := by
  let R := constantMeasure (drift a)
  let S := (volume : Measure ℝ)
  let H := fun x : Env × (ℝ × ℝ) => F (pathsMoved a x.1 x.2)
  have hh : Measurable H := hf.comp (pathsMoved_meas a)
  have h : (∫⁻ z, ∫⁻ p, H (z,p) ∂R.prod S ∂P.prod Q) =
      ∫⁻ p, ∫⁻ z, H (z,p) ∂P.prod Q ∂R.prod S :=
    lintegral_lintegral_swap (f := fun z p => H (z,p)) hh.aemeasurable
  rw [lintegral_prod _ hh.lintegral_prod_right'.aemeasurable,
    lintegral_prod_symm _ hh.lintegral_prod_left'.aemeasurable] at h
  refine Eq.trans ?_ h
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro g
  exact (lintegral_prod _ (hh.comp (measurable_prodMk_left (x := (y,g)))).aemeasurable).symm


theorem product_change {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure X} [SFinite P] {Q : Measure Y} [SFinite Q] {R : Measure Z}
    {H : X × Y → ℝ≥0∞} {K : Z → ℝ≥0∞} {T : X × Y → Z}
    (hH : Measurable H) (hK : Measurable K) (hT : Measurable T)
    (hR : R = (P.prod Q).map T)
    (h : ∀ g, (∫⁻ y, H (y,g) ∂P) = ∫⁻ y, K (T (y,g)) ∂P) :
    (∫⁻ z, H z ∂P.prod Q) = ∫⁻ x, K x ∂R := by
  rw [hR,lintegral_map hK hT,lintegral_prod_symm _ hH.aemeasurable,
    lintegral_prod_symm _ (show Measurable (fun z => K (T z)) from hK.comp hT).aemeasurable]
  exact lintegral_congr h

theorem fixed_integrand (ha : a ∈ Ioo (0:ℝ) 2) (t : Triple) (b c : ℝ)
    {F : Pair → ℝ≥0∞} (hf : Measurable F) (g : Motion) :
    (∫⁻ y, F (pathsMoved a (y,g) (c,b)) ∂freeSource.map (Reconstruct.lateral A ha)) =
    ∫⁻ y, F (shiftDisk a t b (verticalDisk a c (output a (y,g))))
      ∂freeSource.map (Reconstruct.lateral A ha) := by
  simp only [pathsMoved,← raise_output]
  exact shifted_joint A ha t b (raisePath g c) hf

theorem integrand_meas (a b c : ℝ) {F : Pair → ℝ≥0∞} (hf : Measurable F) :
    Measurable (fun z => F (pathsMoved a z (c,b))) := by
  have h : Measurable (fun g => raisePath g c) :=
    raise_meas.comp (measurable_id.prodMk (measurable_const (a := c)))
  exact hf.comp ((output_meas a).comp
    (measurable_fst.prodMk ((along_meas b).comp (h.comp measurable_snd))))

theorem fixed_peak (ha : a ∈ Ioo (0:ℝ) 2) (t : Triple) (b c : ℝ)
    {F : Pair → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, F (pathsMoved a z (c,b))
      ∂(freeSource.map (Reconstruct.lateral A ha)).prod (normLaw A a)) =
      ∫⁻ x, F (shiftDisk a t b (verticalDisk a c x))
        ∂(assembled A a (low ha)).toMeasure := by
  have hh := assembled_centered A ha
  rw [centered_eq_norm] at hh
  have hv : Measurable (verticalDisk a c) :=
    (measurable_fst.add measurable_const).prodMk
      ((continuous_dilate _).measurable.comp measurable_snd)
  have hk : Measurable (fun x => F (shiftDisk a t b (verticalDisk a c x))) :=
    (hf.comp (shift_meas a t b)).comp hv
  exact product_change (integrand_meas a b c hf) hk (output_meas a) hh (fixed_integrand A ha t b c hf)

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
