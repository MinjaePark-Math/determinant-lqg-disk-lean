import DiskDet.StripIndependentHalves

/-! Original disk field and rescaled length driven by an independently sampled continuous trajectory. -/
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

namespace Original

open FunctionField HarmonicMass

def raw (ha : 0 < a) (D : Source) (P : ProbabilityMeasure Motion) : ProbabilityMeasure Pair :=
  ⟨(freeSource.prod P.toMeasure).map (direct A a D),
    Measure.isProbabilityMeasure_map (direct_meas A ha D).aemeasurable⟩

theorem raw_eq (ha : 0 < a) (D : Source) {P : ProbabilityMeasure Motion}
    (hp : P.toMeasure = normLaw A a) :
    raw A ha D P = assembled A a D := by
  apply Subtype.ext
  change (freeSource.prod P.toMeasure).map (direct A a D) = (assembled A a D).toMeasure
  rw [assembled_law,direct_map A ha D,
    ← Measure.map_map (output_meas _) ((snapshot_meas A a D).prodMap measurable_id),
    ← Measure.map_prod_map _ _ (snapshot_meas A a D) measurable_id,Measure.map_id,hp]

theorem raw_limit {c : ℕ → ℝ} (hc : ∀ n, c n ∈ Ioo (0:ℝ) 2) (ht : Tendsto c atTop (𝓝 2))
    {P : ℕ → ProbabilityMeasure Motion} (hp : ∀ n, Conditioned A (hc n) (P n)) :
    Tendsto (fun n => raw A (hc n).1 (low (hc n)) (P n)) atTop
      (𝓝 (raw A (by norm_num : (0:ℝ) < 2) high (bessel A))) := by
  rw [raw_eq A _ high (bessel_law A)]
  exact (projected_joint_limit A hc ht).congr' (Eventually.of_forall fun n =>
    (raw_eq A _ _ (conditioned_unique A (hc n) (hp n))).symm)

theorem valid (ha : a ∈ Ico (2-1/128:ℝ) 2) {P : ProbabilityMeasure Motion}
    (hp : Conditioned A (interior ha) P) :
    Valid a (records (raw A (interior ha).1 (low (interior ha)) P)) := by
  rw [raw_eq A _ _ (conditioned_unique A _ hp)]
  exact assembled_valid A ha

theorem valid_critical :
    Valid 2 (records (raw A (by norm_num : (0:ℝ) < 2) high (bessel A))) := by
  rw [raw_eq A _ _ (bessel_law A)]
  exact endpoint_valid A

theorem poles_zero (a : ℝ) (D : Source) (ω : Ω) (g : Motion) :
    directLength A a D ω g {u | ¬ regular u} = 0 := by
  rw [directLength,Measure.restrict_apply ends_finite.measurableSet]
  have he : {u : B | ¬regular u} ∩ {u | regular u} = ∅ := by
    ext
    simp
  rw [he,measure_empty]

theorem raw_finite (ha : 0 < a) (D : Source) (P : ProbabilityMeasure Motion)
    (hv : Valid a (records (raw A ha D P))) :
    ∀ᵐ x ∂freeSource.prod P.toMeasure, directLength A a D x.1 x.2 univ < ∞ ∧
      0 < directLength A a D x.1 x.2 univ := by
  have hp := hv.positive
  rw [records,ProbabilityMeasure.toMeasure_map,raw,ProbabilityMeasure.coe_mk] at hp
  have hm := ae_of_ae_map (direct_meas A ha D).aemeasurable
    (ae_of_ae_map record_meas.aemeasurable hp)
  filter_upwards [hm] with x hx
  let μ := directLength A a D x.1 x.2
  change 0 < ((finite (clip μ)).mass:ℝ) at hx
  have hμ : μ univ < ∞ := by
    by_contra h
    rw [clip,dif_neg h] at hx
    exact lt_irrefl (0:ℝ) hx
  refine ⟨hμ,?_⟩
  change 0 < μ univ
  rw [← clip_spec hμ,← FiniteMeasure.ennreal_mass]
  exact ENNReal.coe_pos.mpr (by exact_mod_cast hx)

end Original
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
