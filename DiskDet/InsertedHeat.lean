import DiskDet.IntegratedVariation
import DiskDet.HeatBound

/-! # Heat trace with a smooth function inserted on the conformal path -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


variable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ)

def heatWeight (i : ℕ) : ℝ := (system (ray hf a)).diagonal hf i

def insertedHeat (t : ℝ) : ℂ :=
  ∑' i, (heatWeight hf a i : ℂ) * (Real.exp (-(system (ray hf a)).eigen i * t) : ℂ)

theorem inserted_bound (t : ℝ) (i : ℕ) :
    ‖(heatWeight hf a i : ℂ) * (Real.exp (-(system (ray hf a)).eigen i * t) : ℂ)‖ ≤
      ‖(direction hf).op‖ * Real.exp (-(system (ray hf a)).eigen i * t) := by
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.abs_exp]
  exact mul_le_mul_of_nonneg_right ((system (ray hf a)).diagonal_bound hf i)
    (Real.exp_pos _).le

theorem inserted_series {t : ℝ} (ht : 0 < t) :
    HasSum (fun i => (heatWeight hf a i : ℂ) *
      (Real.exp (-(system (ray hf a)).eigen i * t) : ℂ)) (insertedHeat hf a t) :=
  (Summable.of_norm_bounded (((system (ray hf a)).heat_series ht).summable.mul_left
    ‖(direction hf).op‖) (inserted_bound hf a t)).hasSum

theorem inserted_dominated {t : ℝ} (ht : 0 < t) :
    ‖insertedHeat hf a t‖ ≤ ‖(direction hf).op‖ * (system (ray hf a)).heat t := by
  have hn := ((system (ray hf a)).heat_series ht).mul_left ‖(direction hf).op‖
  refine le_of_tendsto_of_tendsto' (Tendsto.norm (inserted_series hf a ht)) hn ?_
  intro s
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => inserted_bound hf a t i)

theorem inserted_continuous : ContinuousOn (insertedHeat hf a) (Ioi 0) := by
  intro t ht
  obtain ⟨u,hu,hut⟩ := exists_between (show 0 < t from ht)
  let S := system (ray hf a)
  have hc : ContinuousOn (insertedHeat hf a) (Ioi u) := by
    refine continuousOn_tsum (f := fun i x => (heatWeight hf a i : ℂ) *
      (Real.exp (-S.eigen i * x) : ℂ)) (fun _ => by fun_prop)
      ((S.heat_series hu).summable.mul_left ‖(direction hf).op‖) ?_
    intro i x hx
    apply (inserted_bound hf a x i).trans
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (direction hf).op)
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left (le_of_lt hx) (neg_nonpos.mpr (S.pos i).le)
  exact (hc.continuousAt (isOpen_Ioi.mem_nhds hut)).continuousWithinAt

theorem inserted_mellin {p : ℝ} (hp : 1 < p) :
    mellin (insertedHeat hf a) p = Complex.Gamma p * (insertion hf p a : ℂ) := by
  let S := system (ray hf a)
  have h := hasSum_mellin (F := insertedHeat hf a) (a := fun i => (heatWeight hf a i : ℂ))
    (p := S.eigen) (s := (p : ℂ)) (fun i => Or.inr (S.pos i))
    (by rw [Complex.ofReal_re]; linarith) (fun _ ht => inserted_series hf a ht)
    (by
      apply Summable.of_nonneg_of_le (fun i => div_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (S.pos i).le _)) _ ((S.negative_powers hp).mul_left ‖(direction hf).op‖)
      intro i
      rw [Complex.ofReal_re,Real.rpow_neg (S.pos i).le,← div_eq_mul_inv,
        Complex.norm_real,Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right (S.diagonal_bound hf i) (Real.rpow_nonneg (S.pos i).le _))
  apply h.unique
  refine ((Complex.hasSum_ofReal.mpr (S.weighted_sum hf hp).hasSum).mul_left
    (Complex.Gamma p)).congr_fun fun i => ?_
  rw [Complex.ofReal_mul,Complex.ofReal_cpow (S.pos i).le,Complex.ofReal_neg,Complex.cpow_neg]
  unfold heatWeight
  dsimp [S]
  ring

end DiskDet.Sobolev.Spectral

