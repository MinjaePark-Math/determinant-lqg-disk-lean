import DiskDet.ThreePointSample

/-! # The unscaled harmonic field and unit length in a common radial ensemble -/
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

def underlying (ν : Perimeter) : Measure BoundaryPoint :=
  (fun p : FiniteMeasure BoundaryPoint => (p : Measure BoundaryPoint)) ν

def forget (w : Record) : Perimeter := w.2.toFiniteMeasure

def sample (x : Seq) : DiskPair :=
  (harmonic hβ x,forget (draw hβ x))

theorem sample_meas : Measurable (sample hβ) := by
  have hc : Continuous forget :=
    ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_snd
  exact (harmonic_meas hβ).prodMk (hc.measurable.comp (draw_meas hβ))

def ensemble : Ensemble :=
  ⟨(source hβ).map (sample hβ),Measure.isProbabilityMeasure_map (sample_meas hβ).aemeasurable⟩

theorem ensemble_harmonic : ∀ᵐ z ∂(ensemble hβ).toMeasure, WeakHarmonic z.1 :=
  (ae_map_iff (p := fun z : DiskPair => WeakHarmonic z.1) (sample_meas hβ).aemeasurable
    (isClosed_weakHarmonic.preimage continuous_fst).measurableSet).mpr (harmonic_ae hβ)

theorem unit_record (x : Seq) : underlying (sample hβ x).2 univ = 1 :=
  measure_univ (μ := (draw hβ x).2.toMeasure)

theorem exact_sample :
    ∀ᵐ x ∂source hβ,
      (sample hβ x).1 = harmonicDistribution x + β • logField -
        (2/β * Real.log (mass hβ x).toReal) • oneImage ∧
      underlying (sample hβ x).2 =
        (unit (Insert.rawLength β (circle hβ x))).map rim := by
  filter_upwards [sample_length hβ] with x hx
  refine ⟨?_,hx⟩
  change harmonic hβ x = _
  rw [harmonic,correction,neg_mul,neg_smul,sub_eq_add_neg]

/-- The field and length after changing the prescribed mass to L. -/
theorem scaled_sample (L : ℝ≥0) :
    ∀ᵐ x ∂source hβ,
      (background β L (sample hβ x)).1 =
        Raw.harmonicPart (draw hβ x).1 +
          ((2 / β * (Real.log L - Real.log (mass hβ x).toReal)) / boundaryCharge β) • oneImage ∧
      underlying (background β L (sample hβ x)).2 =
        (L : ℝ≥0∞) • (unit (Insert.rawLength β (circle hβ x))).map rim := by
  filter_upwards [exact_sample hβ,sample_harmonic hβ] with x hx hy
  constructor
  · change (1 / boundaryCharge β) • ((sample hβ x).1 + _ • oneImage) = _
    rw [hx.1,← hy,smul_add,smul_sub,smul_smul,one_div,inv_mul_cancel₀ (radial_charge_pos hβ).ne',
      one_smul,smul_smul,smul_smul,sub_eq_add_neg,add_assoc,← neg_smul,← add_smul]
    congr 2
    ring
  · change (L : ℝ≥0∞) • underlying (sample hβ x).2 = _
    rw [hx.2]

theorem fixed_energy (B : SmoothBasis) (L : ℝ≥0) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    let P := fun n => pairLaw B (scaled (ensemble hβ) β L) n p q
    (∀ n, (P n).toMeasure = (qDisk B (ensemble hβ) p β L).toMeasure.withDensity
      (perimeterWeight B energyDet n p q)) ∧
    (∀ n, (P n).toMeasure.map Prod.snd =
      (ensemble hβ).toMeasure.map (dilate L ∘ Prod.snd)) ∧
    Tendsto P atTop (𝓝 (qDisk B (ensemble hβ) q β L)) :=
  fixed_perimeter B energyDet_formula (ensemble_harmonic hβ) β L hp hq

end ThreePoint

end DiskDet.Sobolev.Change

