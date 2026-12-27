import DiskDet.ThreePointWeight

/-! # Measurable reconstruction of the perimeter and additive constant from the mode sequence -/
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

open HarmonicMass Readout

def boundaryRead (y : Seq) : ProbabilityMeasure Boundary := (data hβ).unit y

theorem boundaryRead_meas : Measurable (boundaryRead hβ) := (data hβ).measurable_unit

def constantRead (L : ℝ≥0) (y : Seq) :=
  (2 / β * (Real.log L - Real.log ((data hβ).mass y))) / boundaryCharge β

theorem constantRead_meas (L : ℝ≥0) : Measurable (constantRead hβ L) :=
  (measurable_const.mul (measurable_const.sub (data hβ).measurable_mass.log)).div_const _

def lengthRead (L : ℝ≥0) (y : Seq) := dilate L (forget (y,boundaryRead hβ y))

theorem lengthRead_meas (L : ℝ≥0) : Measurable (lengthRead hβ L) := by
  have hc : Continuous forget := ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_snd
  exact (continuous_dilate L).measurable.comp
    (hc.measurable.comp (measurable_id.prodMk (boundaryRead_meas hβ)))

theorem constant_offset :
    ∀ᵐ x ∂source hβ, ∀ L, constantRead hβ L (draw hβ x).1 = offset hβ L x := by
  filter_upwards [(source_ac hβ).ae_le (circle_perimeter hβ)] with x hx L
  have he : (data hβ).mass (draw hβ x).1 = (mass hβ x).toReal :=
    (record_at (circle_meas hβ) (radial_charge_pos hβ) hx).1
  rw [constantRead,he,offset]

variable (B : SmoothBasis) (L : ℝ≥0)

def assemblePair (w : H0) : DiskPair :=
  let y := Raw.read B w
  (w + constantRead hβ L y • oneImage,lengthRead hβ L y)

theorem assemblePair_meas : Measurable (assemblePair hβ B L) :=
  (measurable_id.add (((constantRead_meas hβ L).comp (Raw.measurable_read B)).smul
    measurable_const)).prodMk ((lengthRead_meas hβ L).comp (Raw.measurable_read B))

theorem centered_modes {p : ℝ} (hp : 0 < p) :
    ∀ᵐ z ∂joint hβ p, Raw.read B (centerField B (produce hβ B L z)) = (draw hβ z.2).1 := by
  have hs : ∀ᵐ x ∂source hβ, Summable (fun j => (draw hβ x).1 j • planeMode j) :=
    (source_ac hβ).ae_le (Raw.affine_summable_ae (boundaryCharge β) β)
  have hcenter := center_sample hβ B L hp
  unfold joint at *
  filter_upwards [hcenter,Measure.quasiMeasurePreserving_fst.ae (bulk_ae B hp),
    Measure.quasiMeasurePreserving_snd.ae hs] with z h hx hy
  have hc := coordinates_series B _ _ 0 hx hy
  rw [zero_smul,add_zero,← show Readout.field id planeMode (draw hβ z.2).1 =
      ∑' j, (draw hβ z.2).1 j • planeMode j from hy.hasSum.tendsto_sum_nat.limUnder_eq] at hc
  rw [Function.comp_apply,Function.comp_apply] at h
  rw [h]
  exact congrArg (fun e => e.1.2) hc

theorem sample_reconstruction {p : ℝ} (hp : 0 < p) :
    assemblePair hβ B L ∘ centerField B ∘ produce hβ B L =ᵐ[joint hβ p] produce hβ B L := by
  have he : ∀ᵐ z ∂joint hβ p, ∀ l, constantRead hβ l (draw hβ z.2).1 = offset hβ l z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (constant_offset hβ)
  filter_upwards [he,centered_modes hβ B L hp,produce_coords hβ B L hp,center_sample hβ B L hp]
    with z ho hm hz hc
  simp only [Function.comp_apply] at hc ⊢
  unfold assemblePair
  simp only [hm,ho]
  rw [hc]
  exact Prod.ext hz.1.symm rfl

theorem reconstruct_law {a : Charges} (ha : a.β ∈ Ioo (0:ℝ) 2) :
    (radialTarget B a ha).toMeasure.map (assemblePair ha B L) =
      (qDisk B (ensemble ha) a.q a.β L).toMeasure := by
  rw [← centered_eq_target B L ha,← produce_law ha B L a.hq,
    Measure.map_map (measurable_centerField _) (produce_meas _ _ _),
    Measure.map_map (assemblePair_meas _ _ _) ((measurable_centerField _).comp (produce_meas _ _ _))]
  exact Measure.map_congr (sample_reconstruction ha B L a.hq)

end ThreePoint

end DiskDet.Sobolev.Change

