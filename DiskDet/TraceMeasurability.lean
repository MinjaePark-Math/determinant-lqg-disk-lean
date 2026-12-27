import DiskDet.TracePolynomial
import DiskDet.AveragedHeat

/-! # Measurability of the insertion as a limit of polynomial traces -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open Polynomial
variable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)

theorem trace_error {a t ε y : ℝ} {q : ℝ[X]} (ht : 0 < t) (hy : HasSum (polyTerm hf q a) y)
    (he : ∀ i, |q.eval (mu hf a i) - profile t (mu hf a i)| ≤ ε) :
    dist (y : ℂ) (insertedHeat hf a t) ≤ ε * Z hf 2 a * ‖(direction hf).op‖ := by
  rw [dist_eq_norm]
  have he' := (Complex.hasSum_ofReal.mpr hy).sub (inserted_series hf a ht)
  have hs := ((square_sum hf a).mul_left ε).mul_right ‖(direction hf).op‖
  refine le_of_tendsto_of_tendsto' (Tendsto.norm he') hs ?_
  intro s
  apply norm_sum_le_of_le
  intro i _
  rw [← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    ← profile_eq hf t a i,polyTerm]
  rw [show q.eval (mu hf a i) * mu hf a i ^ 2 * heatWeight hf a i -
        heatWeight hf a i * (profile t (mu hf a i) * mu hf a i ^ 2) =
        (q.eval (mu hf a i) - profile t (mu hf a i)) * mu hf a i ^ 2 * heatWeight hf a i by ring]
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (mu hf a i))]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (he i) (sq_nonneg _))
    ((system (ray hf a)).diagonal_bound hf i) (abs_nonneg _)
    (mul_nonneg ((abs_nonneg _).trans (he i)) (sq_nonneg _))

theorem trace_measurable : TraceMeasurable hf := by
  intro t ht
  obtain ⟨q,hq⟩ := profile_approx ht
  choose F hm hs using fun n => poly_measurable hf (q n)
  apply measurable_of_tendsto_metrizable (f := fun n a => (F n a : ℂ))
    (fun n => Complex.measurable_ofReal.comp (hm n))
  apply tendsto_pi_nhds.mpr
  intro a
  obtain ⟨d,hd,hl⟩ := (system (ray hf a)).gap
  have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
    (Z hf 2 a)).mul_const ‖(direction hf).op‖
  rw [zero_mul,zero_mul] at hlim
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ => dist_nonneg)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d⁻¹)] with n hn
  apply trace_error hf ht (hs n a)
  intro i
  exact (hq n _ ⟨(mu_pos hf a i).le,(inv_anti₀ hd (hl i)).trans hn⟩).le

end DiskDet.Sobolev.Spectral

