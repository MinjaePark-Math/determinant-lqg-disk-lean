import DiskDet.ThreePointEnsemble

/-! # The independent bulk coupling and readout of the radial disk ensemble -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace ThreePoint

open Subcritical DiskInsertions
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] Chart.prob_std

variable {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) 2)

open Readout HarmonicMass
variable (B : SmoothBasis) (L : ℝ≥0)

def joint (p : ℝ) := (SequenceLaw.source p).prod (source hβ)

def produce (z : Seq × Seq) : DiskPair :=
  let w := background β L (sample hβ z.2)
  (Readout.field id (bulk B.e) z.1 + w.1,w.2)

theorem produce_meas : Measurable (produce hβ B L) := by
  have hw := (background_continuous β L).measurable.comp ((sample_meas hβ).comp
    (measurable_snd : Measurable (Prod.snd : Seq × Seq → Seq)))
  exact (((measurable_field id _).comp measurable_fst).add hw.fst).prodMk hw.snd

theorem produce_law {p : ℝ} (hp : 0 < p) :
    (joint hβ p).map (produce hβ B L) = (qDisk B (ensemble hβ) p β L).toMeasure := by
  let g := background β L ∘ sample hβ
  have hg : MeasurePreserving g (source hβ) (scaled (ensemble hβ) β L).toMeasure := by
    refine ⟨(background_continuous _ _).measurable.comp (sample_meas hβ),?_⟩
    rw [scaled,ProbabilityMeasure.toMeasure_map]
    exact (Measure.map_map (background_continuous β L).measurable (sample_meas hβ)).symm
  let f : Seq × Seq → DiskPair × Seq := Prod.map g id ∘ Prod.swap
  have hf : MeasurePreserving f (joint hβ p)
      ((scaled (ensemble hβ) β L).toMeasure.prod (SequenceLaw.source p)) :=
    (hg.prod (MeasurePreserving.id _)).comp Measure.measurePreserving_swap
  have ho : Measurable (FixedBoundary.observe (B := Perimeter) (bulk B.e)) :=
    ((measurable_fst.comp measurable_fst).add
      ((measurable_field id _).comp measurable_snd)).prodMk (measurable_snd.comp measurable_fst)
  rw [qDisk,jointLaw_eq B _ hp,← hf.map_eq,Measure.map_map ho hf.measurable]
  apply congrArg (fun U => (joint hβ p).map U)
  funext z
  exact Prod.ext (add_comm _ _) rfl

def offset (x : Seq) :=
  (2 / β * (Real.log L - Real.log (mass hβ x).toReal)) / boundaryCharge β

def realization (z : Seq × Seq) := (z.1,draw hβ z.2)

theorem realization_law (p : ℝ) :
    MeasurePreserving (realization hβ) (joint hβ p) (sampleLaw p (radialRecord hβ).toMeasure) :=
  (MeasurePreserving.id (SequenceLaw.source p)).prod
    (show MeasurePreserving (draw hβ) (source hβ) (radialRecord hβ).toMeasure from
      ⟨draw_meas hβ,sampled hβ⟩)

theorem produce_coords {p : ℝ} (hp : 0 < p) :
    ∀ᵐ z ∂joint hβ p,
      (produce hβ B L z).1 = centeredSample B (realization hβ z) + offset hβ L z.2 • oneImage ∧
      coordinates B (produce hβ B L z).1 = ((z.1,(draw hβ z.2).1),offset hβ L z.2) := by
  have hs : ∀ᵐ x ∂source hβ, Summable (fun j => (draw hβ x).1 j • planeMode j) :=
    (source_ac hβ).ae_le (Raw.affine_summable_ae (boundaryCharge β) β)
  unfold joint
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (bulk_ae B hp),
    Measure.quasiMeasurePreserving_snd.ae hs,
    Measure.quasiMeasurePreserving_snd.ae (scaled_sample hβ L)] with z hx hy hz
  change Readout.field id (bulk B.e) z.1 + (background β L (sample hβ z.2)).1 = _ ∧
    coordinates B (Readout.field id (bulk B.e) z.1 + (background β L (sample hβ z.2)).1) = _
  rw [hz.1,Raw.harmonic_eq hy,← add_assoc]
  have hsum : Readout.field id planeMode (draw hβ z.2).1 =
      ∑' j, (draw hβ z.2).1 j • planeMode j := hy.hasSum.tendsto_sum_nat.limUnder_eq
  refine ⟨?_,coordinates_series B _ _ _ hx hy⟩
  rw [← hsum]
  rfl

end ThreePoint

end DiskDet.Sobolev.Change

