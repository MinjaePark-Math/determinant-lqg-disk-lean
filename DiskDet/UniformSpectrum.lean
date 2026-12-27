import DiskDet.InsertedHeat

/-! # Uniform estimates over the unit conformal path -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


variable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)

theorem uniform_square : ∃ K : ℝ, 0 < K ∧
    ∀ a ∈ Icc (0:ℝ) 1, Z hf 2 a ≤ K := by
  let K := |Z hf 2 0| + |Z hf 2 1| + 1
  refine ⟨K, by unfold K; positivity, fun a ha => ?_⟩
  have h := supports hf (show (1:ℝ) < 2 by norm_num) a 0
  have j := supports hf (show (1:ℝ) < 2 by norm_num) a 1
  have he := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha.2)
  have hj := mul_le_mul_of_nonneg_left j ha.1
  have f₀ : Z hf 2 0 ≤ K := by unfold K; linarith [le_abs_self (Z hf 2 0),abs_nonneg (Z hf 2 1)]
  have f₁ : Z hf 2 1 ≤ K := by unfold K; linarith [le_abs_self (Z hf 2 1),abs_nonneg (Z hf 2 0)]
  linarith [mul_le_mul_of_nonneg_left f₀ (sub_nonneg.mpr ha.2),mul_le_mul_of_nonneg_left f₁ ha.1]

theorem square_sum (a : ℝ) :
    HasSum (fun i => (((system (ray hf a)).eigen i)⁻¹)^2) (Z hf 2 a) := by
  let S := system (ray hf a)
  refine (S.negative_powers (show (1:ℝ) < 2 by norm_num)).hasSum.congr_fun fun i => ?_
  rw [Real.rpow_neg (S.pos i).le,Real.rpow_two,inv_pow]

theorem uniform_gap : ∃ d : ℝ, 0 < d ∧
    ∀ a ∈ Icc (0:ℝ) 1, ∀ i, d ≤ (system (ray hf a)).eigen i := by
  obtain ⟨K,hK,hk⟩ := uniform_square hf
  refine ⟨(K+1)⁻¹, by positivity, fun a ha i => ?_⟩
  let S := system (ray hf a)
  have hi : ((S.eigen i)⁻¹)^2 ≤ K :=
    (le_hasSum (square_sum hf a) i (fun j _ => sq_nonneg _)).trans (hk a ha)
  rw [inv_le_comm₀ (by positivity) (S.pos i)]
  nlinarith [sq_nonneg ((S.eigen i)⁻¹ - 1)]

theorem uniform_inserted : ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧
    ∀ a ∈ Icc (0:ℝ) 1, ∀ t : ℝ, 0 < t →
      ‖insertedHeat hf a t‖ ≤ C / t^2 * Real.exp (-d*t) := by
  obtain ⟨K,hK,hk⟩ := uniform_square hf
  obtain ⟨r,hr,hg⟩ := uniform_gap hf
  refine ⟨8*K*‖(direction hf).op‖,r/2,by positivity,by positivity,fun a ha t ht => ?_⟩
  let S := system (ray hf a)
  have hh := ((square_sum hf a).mul_left (2/(t/2)^2)).mul_right (Real.exp (-(r/2)*t))
  have he : S.heat t ≤ 2/(t/2)^2 * Z hf 2 a * Real.exp (-(r/2)*t) := by
    apply hasSum_le _ (S.heat_series ht) hh
    intro i
    rw [show -S.eigen i*t = -S.eigen i*(t/2) + -S.eigen i*(t/2) by ring,Real.exp_add]
    exact mul_le_mul (S.heat_bound (half_pos ht) i)
      (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right (hg a ha i) ht.le]))
      (Real.exp_pos _).le (by positivity)
  apply (inserted_dominated hf a ht).trans
  apply (mul_le_mul_of_nonneg_left he (norm_nonneg (direction hf).op)).trans
  calc
    _ = 8 * Z hf 2 a * ‖(direction hf).op‖ / t^2 * Real.exp (-(r/2)*t) := by ring
    _ ≤ _ := by gcongr; exact hk a ha

end DiskDet.Sobolev.Spectral

