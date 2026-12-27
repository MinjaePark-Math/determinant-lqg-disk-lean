import DiskDet.SemicirclePerimeterIntegral
import DiskDet.SemicircleFieldBias

/-! # Disintegrating the three-insertion constant by its perimeter
For arbitrary joint nonnegative tests we compute the product of the
perimeter density and the normalized bias on the centered field. -/
open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart Sobolev.Change Barrier DiskInsertions
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => FreeSample
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000

open ModeChange.Subcritical HarmonicMass UniformEmbedding
variable {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2) (B : SmoothBasis)

open ModeChange (boundaryCharge)

def biasMass := ∫⁻ h, ENNReal.ofReal (fieldPower ha B h) ∂(centeredLaw B 1 1).toMeasure

theorem biasMass_bounds : 0 < biasMass ha B ∧ biasMass ha B < ⊤ := by
  have hn (h) : 0 ≤ fieldPower ha B h :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hm := field_moment ha B
  rw [biasMass,← ofReal_integral_eq_lintegral_ofReal hm.1 (ae_of_all _ hn)]
  exact ⟨ENNReal.ofReal_pos.mpr hm.2,ENNReal.ofReal_lt_top⟩

theorem unnormalize_bias {f : H0 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ h, ENNReal.ofReal (fieldPower ha B h) * f h ∂(centeredLaw B 1 1).toMeasure) =
      biasMass ha B * ∫⁻ h, f h ∂biasedLaw ha B := by
  have hm := (fieldPower_meas ha B).ennreal_ofReal
  have hz := biasMass_bounds ha B
  have hnorm : Measurable (DiskDet.Boundary.normalize (centeredLaw B 1 1).toMeasure
      (fun h => ENNReal.ofReal (fieldPower ha B h))) := hm.div_const _
  rw [biasedLaw,lintegral_withDensity_eq_lintegral_mul _ hnorm hf,
    ← lintegral_const_mul' _ _ hz.2.ne]
  apply lintegral_congr
  intro h
  change _ = biasMass ha B * (ENNReal.ofReal (fieldPower ha B h) / biasMass ha B * f h)
  rw [← mul_assoc,ENNReal.mul_div_cancel hz.1.ne' hz.2.ne]

theorem inserted_constant (ha : 0 < a) {m : ℝ} (hm : 0 < m) (f : ℝ → ℝ≥0∞) :
    (∫⁻ c : ℝ, ENNReal.ofReal (exp ((3*a/2-boundaryCharge a)*c)) * f (m * exp (a/2*c))) =
      ∫⁻ L in Ioi (0:ℝ), ENNReal.ofReal (2/a * L ^ (1-4/a^2)) *
        (ENNReal.ofReal (m ^ (4/a^2-2 : ℝ)) * f L) := by
  have h := perimeter_substitution hm (half_pos ha) (4/a^2-2) (fun _ L => f L)
  rw [show -(4/a^2-2)*(a/2) = 3*a/2-boundaryCharge a by
        unfold boundaryCharge; field_simp; ring,
      show -1-(4/a^2-2) = 1-4/a^2 by ring] at h
  refine h.trans ?_
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  have hpos : 0 < L := hL
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

/-- Independence of the perimeter and the centered field after the tilt.
No assumption on finiteness of either side is needed. -/
theorem field_disintegration {f : ℝ × H0 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ h, ∫⁻ c : ℝ, ENNReal.ofReal (exp ((3*a/2-boundaryCharge a)*c)) *
       f ((fieldRaw ha B h univ).toReal * exp (a/2*c),h) ∂volume ∂(centeredLaw B 1 1).toMeasure) =
     ∫⁻ L in Ioi (0:ℝ), ENNReal.ofReal (2/a * L ^ (1-4/a^2)) *
       (biasMass ha B * ∫⁻ h, f (L,h) ∂biasedLaw ha B) := by
  let D := fun L : ℝ => ENNReal.ofReal (2/a * L ^ (1-4/a^2))
  let W := fun h => ENNReal.ofReal (fieldPower ha B h)
  have hd : Measurable D := (measurable_const.mul
    (measurable_id.pow_const (1-4/a^2 : ℝ))).ennreal_ofReal
  have hw : Measurable W := (fieldPower_meas ha B).ennreal_ofReal
  have hm : Measurable (fun z : H0 × ℝ => D z.2 * (W z.1 * f (z.2,z.1))) :=
    (hd.comp measurable_snd).mul ((hw.comp measurable_fst).mul (hf.comp measurable_swap))
  refine Eq.trans (b := ∫⁻ h, ∫⁻ L in Ioi (0:ℝ), D L * (W h * f (L,h)) ∂volume
    ∂(centeredLaw B 1 1).toMeasure) (lintegral_congr_ae ?_) ?_
  · filter_upwards [field_perimeter ha B] with h hh
    exact inserted_constant ha.1 (ENNReal.toReal_pos hh.1.ne' hh.2.ne) (fun L => f (L,h))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro L
  have ht : Measurable (fun h => f (L,h)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_const_mul _ (hw.mul ht)]
  exact congrArg (D L * ·) (unnormalize_bias ha B ht)


end DiskDet.Semicircle
end
