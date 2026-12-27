import DiskDet.StripFullIndependent
import DiskDet.StripCenteredLaw
import DiskDet.StripJointPoles

/-! Disintegrate the radial law while retaining any independent observable of the same free field. -/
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


theorem split_radial (a : ℝ) {Y : Ω → W} (hm : Measurable Y)
    (hi : IndepFun (path A) Y freeSource) {F : W × Motion → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, F (Y z.1,absolutePath A (drift a) z) ∂infinite a) =
      ∫⁻ y, ∫⁻ g, F (y,g) ∂radialMeasure A (drift a) ∂freeSource.map Y := by
  let d := drift a
  let G := fun p : (W × Motion) × ℝ => F (p.1.1,realize d (p.1.2,p.2))
  have hg : Measurable G := hf.comp (measurable_fst.fst.prodMk
    ((realize_meas d).comp (measurable_fst.snd.prodMk measurable_snd)))
  let H := fun q => ∫⁻ b, G (q,b) ∂constantMeasure d
  have hh : Measurable H := hg.lintegral_prod_right'
  have he := (indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable
    (path_meas A).aemeasurable).mp hi.symm
  have hz : Measurable (fun z : Ω × ℝ => F (Y z.1,absolutePath A d z)) :=
    hf.comp ((hm.comp measurable_fst).prodMk (absolute_meas A d))
  rw [infinite,← drift_eq]
  change (∫⁻ z, F (Y z.1,absolutePath A d z) ∂freeSource.prod (constantMeasure d)) = _
  rw [lintegral_prod _ hz.aemeasurable]
  change (∫⁻ ω, H (Y ω,path A ω) ∂freeSource) = _
  rw [← lintegral_map hh (hm.prodMk (path_meas A)),he,lintegral_prod _ hh.aemeasurable]
  apply lintegral_congr
  intro y
  have hfy : Measurable (fun g => F (y,g)) := hf.comp measurable_prodMk_left
  rw [radialMeasure,lintegral_map hfy (realize_meas _)]
  exact (lintegral_prod _ (hfy.comp (realize_meas d)).aemeasurable).symm

theorem joint_radial (ha : a ∈ Ioo (0:ℝ) 2) {Y : Ω → W} (hm : Measurable Y)
    (hi : IndepFun (path A) Y freeSource) {F : W × Motion → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, F (Y z.1,absolutePath A (drift a) z) ∂infinite a) =
      peakMass A ha * ∫⁻ y, ∫⁻ g, ∫⁻ c, ∫⁻ b : ℝ, F (y,along b (raisePath g c))
        ∂volume ∂constantMeasure (drift a) ∂(centeredLaw A ha).toMeasure ∂freeSource.map Y := by
  rw [split_radial A a hm hi hf,← lintegral_const_mul' _ _ (peakMass_finite_all A ha)]
  exact lintegral_congr fun _ => radial_decomposition A ha (hf.comp measurable_prodMk_left)

end Fixed
end Radius
end DiskDet.TripleAction.Strip
