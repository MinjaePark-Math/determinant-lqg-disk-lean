import DiskDet.ThreePointCoupling

/-! # The same centered law from the full disk and the mode record -/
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

def centerField (B : SmoothBasis) (z : DiskPair) := z.1 - (coordinates B z.1).2 • oneImage

theorem measurable_centerField (B : SmoothBasis) : Measurable (centerField B) :=
  measurable_fst.sub (((measurable_coordinates B).comp measurable_fst).snd.smul measurable_const)

variable (B : SmoothBasis) (L : ℝ≥0)

theorem center_sample {p : ℝ} (hp : 0 < p) :
    centerField B ∘ produce hβ B L =ᵐ[joint hβ p] centeredSample B ∘ realization hβ := by
  filter_upwards [produce_coords hβ B L hp] with z hz
  rw [Function.comp_apply,centerField,hz.2,hz.1,add_sub_cancel_right]
  rfl

theorem centered_disk {p : ℝ} (hp : 0 < p) :
    (qDisk B (ensemble hβ) p β L).toMeasure.map (centerField B) =
      (sampleLaw p (radialRecord hβ).toMeasure).map (centeredSample B) := by
  have hr := realization_law hβ p
  rw [← produce_law hβ B L hp,Measure.map_map (measurable_centerField _) (produce_meas _ _ _),
    ← hr.map_eq,Measure.map_map (measurable_centeredSample _) hr.measurable]
  exact Measure.map_congr (center_sample hβ B L hp)

theorem centered_eq_target {a : Charges} (ha : a.β ∈ Ioo (0:ℝ) 2) :
    (qDisk B (ensemble ha) a.q a.β L).toMeasure.map (centerField B) =
      (radialTarget B a ha).toMeasure :=
  centered_disk ha B L a.hq

theorem normalized_length :
    ∀ᵐ x ∂source hβ, underlying (sample hβ x).2 =
      ((data hβ).unit (draw hβ x).1 : Measure Boundary) :=
  ae_of_all _ (fun _ => rfl)

theorem recovery_on_sample (L : ℝ≥0) (hL : 0 < L) :
    ∀ᵐ x ∂source hβ,
      (data hβ).recover B (Raw.harmonicPart (draw hβ x).1) =
        ENNReal.ofReal (Real.exp (-(speed (boundaryCharge β) β) * offset hβ L x)) •
          underlying (background β L (sample hβ x)).2 := by
  have hq := radial_charge_pos hβ
  filter_upwards [(source_ac hβ).ae_le (Raw.affine_summable_ae (boundaryCharge β) β),
    (source_ac hβ).ae_le (circle_perimeter hβ),normalized_length hβ] with x hx hp hlen
  have he : (data hβ).mass (draw hβ x).1 = (mass hβ x).toReal :=
    (record_at (circle_meas hβ) hq hp).1
  have hread : Raw.read B (Raw.harmonicPart (draw hβ x).1) = (draw hβ x).1 :=
    Raw.read_harmonic B hx
  have hunit : underlying (background β L (sample hβ x)).2 =
      ENNReal.ofReal (L:ℝ) • length ((data hβ).state (draw hβ x).1) := by
    rw [ENNReal.ofReal_coe_nnreal]
    change (L:ℝ≥0∞) • underlying (sample hβ x).2 = _
    rw [hlen]
    rfl
  have hconst : offset hβ L x =
      (data hβ).constant (speed (boundaryCharge β) β) L (draw hβ x).1 := by
    rw [offset,Raw.constant,he,speed]
    have ht := hβ.1.ne'
    field_simp
  rw [Raw.recover,hread,hunit,hconst]
  exact ((data hβ).cancel (by unfold speed; exact div_pos (mul_pos hβ.1 hq) (by norm_num))
    (show (0:ℝ) < L by exact_mod_cast hL) _).symm

end ThreePoint

end DiskDet.Sobolev.Change

