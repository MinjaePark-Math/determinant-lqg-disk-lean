import DiskDet.StripPassage
import DiskDet.StripDiffuse
import DiskDet.StripIntegrability

/-! Raw, finite and biased probability laws on the same realization.
The perimeter on each band is already expressed in near-critical units. -/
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

namespace Bands
variable {S T : Type} [MeasurableSpace S] [MeasurableSpace T]
local notation "FM" => FiniteMeasure BoundaryPoint

variable (b : Bands S T BoundaryPoint) (a : ℝ)
    (P : Measure S) (Q : Measure T) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {M : ℝ≥0∞}

def joint {F : S × T → LocalDual} (hf : Measurable F) : ProbabilityMeasure Pair :=
  ProbabilityMeasure.map (⟨P.prod Q,inferInstance⟩ : ProbabilityMeasure (S × T))
    (hf.prodMk (b.total_meas a)).aemeasurable

theorem joint_moment {F : S × T → LocalDual} (hf : Measurable F)
    (hM : M ≠ ∞) (ha : 1 ≤ a) (he : b.Estimate P Q M) :
    Integrable (power (3/4)) (b.joint a P Q hf).toMeasure ∧
    (∫ x, power (3/4) x ∂(b.joint a P Q hf).toMeasure) ≤ (∑' k, cost M k).toReal := by
  refine real_moment (power_meas _) (cost_finite hM)
    (ae_of_all _ fun _ => Real.rpow_nonneg (NNReal.coe_nonneg _) _) ?_
  rw [joint,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.coe_mk,
    lintegral_map (power_meas _).ennreal_ofReal (hf.prodMk (b.total_meas a))]
  refine le_trans (lintegral_mono_ae ?_) (b.tail_moment a P Q ha he 0)
  filter_upwards [b.finite_ae a P Q ha he hM] with x hx
  change ENNReal.ofReal (((finite (b.total a x)).mass:ℝ) ^ (3/4:ℝ)) ≤ _
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_coe_nnreal,FiniteMeasure.ennreal_mass,b.total_spec a hx]

theorem joint_positive {F : S × T → LocalDual} (hf : Measurable F)
    (hfin : ∀ᵐ x ∂P.prod Q, IsFiniteMeasure (b.tail a 0 x))
    (hn : ∀ᵐ y ∂P, ∃ k, b.lateral k y ≠ 0) :
    ∀ᵐ z ∂(b.joint a P Q hf).toMeasure, finite z.2 ≠ 0 := by
  letI : T2Space Perimeter := inferInstanceAs (T2Space FM)
  rw [joint,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.coe_mk]
  have hm : MeasurableSet {z : Pair | finite z.2 ≠ 0} :=
    (measurableSet_singleton (show Perimeter from (0 : FM))).compl.preimage measurable_snd
  apply (ae_map_iff (hf.prodMk (b.total_meas a)).aemeasurable hm).mpr
  have hp : MeasurePreserving Prod.fst (P.prod Q) P := measurePreserving_fst
  filter_upwards [hfin,hp.quasiMeasurePreserving.ae hn] with x hx h
  intro he
  apply b.positive a (x := x) h
  rw [← b.total_spec a hx,he]
  rfl

theorem normalized_diffuse {F : S × T → LocalDual} (hf : Measurable F)
    (hfin : ∀ᵐ x ∂P.prod Q, IsFiniteMeasure (b.tail a 0 x))
    (hn : ∀ᵐ y ∂P, ∃ k, b.lateral k y ≠ 0)
    (hd : ∀ᵐ y ∂P, ∀ k, NoAtoms (b.lateral k y)) :
    ∀ᵐ z ∂(records (b.joint a P Q hf)).toMeasure, NoAtoms z.2.2.toMeasure := by
  have hm : MeasurableSet {z : Sample | NoAtoms z.2.2.toMeasure} :=
    Palm.diffuse_meas.preimage measurable_snd
  rw [records,ProbabilityMeasure.toMeasure_map,joint,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.coe_mk,Measure.map_map record_meas (hf.prodMk (b.total_meas a))]
  apply (ae_map_iff (record_meas.comp (hf.prodMk (b.total_meas a))).aemeasurable hm).mpr
  have hp : MeasurePreserving Prod.fst (P.prod Q) P := measurePreserving_fst
  filter_upwards [hfin,hp.quasiMeasurePreserving.ae (hn.and hd)] with x hx h
  have hz : finite (b.total a x) ≠ 0 := by
    intro he
    apply b.positive a (x := x) h.1
    rw [← b.total_spec a hx,he]
    rfl
  change NoAtoms (finite (b.total a x)).normalize.toMeasure
  rw [normalized_eval _ hz,b.total_spec a hx]
  letI := b.diffuse a (x := x) h.2
  exact ⟨fun z => Measure.smul_absolutelyContinuous (measure_singleton z)⟩

theorem valid {F : S × T → LocalDual} (hf : Measurable F)
    (hM : M ≠ ∞) (ha : 1 ≤ a) (hu : a ≤ 2) (hl : 16/7 ≤ a^2)
    (he : b.Estimate P Q M) (hn : ∀ᵐ y ∂P, ∃ k, b.lateral k y ≠ 0) :
    Valid a (records (b.joint a P Q hf)) :=
  valid_of_moment ⟨by linarith,hu⟩ (bound_on_exponent hl)
    (b.joint_positive a P Q hf (b.finite_ae a P Q ha he hM) hn)
    (b.joint_moment a P Q hf hM ha he).1

end Bands
end Radius
end DiskDet.TripleAction.Strip
