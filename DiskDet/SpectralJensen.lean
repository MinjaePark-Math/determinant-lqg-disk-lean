import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact
import DiskDet.SobolevInjection
import DiskDet.DiskTorus
import DiskDet.SobolevBasis

/-! # A weighted trace bound from convexity and the finite Bessel inequality -/
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open FourierTrace

variable {p C : ℝ} {K I : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem subprobability (hp : 1 < p) (s : Finset K) (u v : K → ℝ)
    (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) (hs : ∑ k ∈ s, u k ≤ 1) :
    (∑ k ∈ s, u k * v k)^p ≤ ∑ k ∈ s, u k * (v k)^p := by
  let a := fun i : Option K => i.elim (1-∑ k ∈ s, u k) u
  let b := fun i : Option K => i.elim 0 v
  have ha : ∀ i ∈ Finset.insertNone s, 0 ≤ a i := by
    rintro (_|i) _
    · exact sub_nonneg.mpr hs
    · exact hu i
  have hb : ∀ i ∈ Finset.insertNone s, b i ∈ Ici 0 := by
    rintro (_|i) _
    · exact le_refl (0:ℝ)
    · exact hv i
  have ht : ∑ i ∈ Finset.insertNone s, a i = 1 := by
    rw [Finset.sum_insertNone]
    exact sub_add_cancel _ _
  have h := (convexOn_rpow hp.le).map_sum_le ha ht hb
  simpa [Finset.sum_insertNone,a,b,Real.zero_rpow (by linarith : p ≠ 0)] using h

theorem finite_trace (hp : 1 < p) (hC : 0 < C)
    {e : I → H} (he : Orthonormal ℝ e) (c : K → H →ₗ[ℝ] ℝ) (w : K → ℝ) (hw : ∀ k, 0 < w k)
    (hb : ∀ u (t : Finset K), (∑ k ∈ t, w k * (c k u)^2) ≤ C * ‖u‖^2)
    (s : Finset I) (t : Finset K) :
    ∑ i ∈ s, (∑ k ∈ t, (c k (e i))^2)^p ≤ ∑ k ∈ t, (C / w k)^p := by
  let a := fun i k => w k * (c k (e i))^2 / C
  let b := fun k => C / w k
  have ha (i k) : 0 ≤ a i k := div_nonneg (mul_nonneg (hw k).le (sq_nonneg _)) hC.le
  have ht (i) : ∑ k ∈ t, a i k ≤ 1 := by
    unfold a
    rw [← Finset.sum_div,div_le_iff₀ hC,one_mul]
    simpa only [he.1 i,one_pow,mul_one] using hb (e i) t
  have h₁ (k) : ∑ i ∈ s, a i k ≤ 1 := by
    have hh := coefficient_bound e he (c k) (hw k) hC
      (fun x => by simpa only [Finset.sum_singleton] using hb x {k}) s
    unfold a
    rw [← Finset.sum_div,← Finset.mul_sum,div_le_iff₀ hC,one_mul,mul_comm]
    exact (le_div_iff₀ (hw k)).mp hh
  have heq (i k) : a i k * b k = (c k (e i))^2 := by
    have h := hw k
    unfold a b
    field_simp
  simp_rw [← heq]
  apply (Finset.sum_le_sum (fun i _ => subprobability hp t (a i) b (ha i)
    (fun k => (div_pos hC (hw k)).le) (ht i))).trans
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (div_pos hC (hw k)).le _) (h₁ k)

theorem diagonal_powers (hp : 1 < p) (hC : 0 < C)
    {e : I → H} (he : Orthonormal ℝ e) (c : K → H →ₗ[ℝ] ℝ) (w : K → ℝ) (hw : ∀ k, 0 < w k)
    (hw' : Summable (fun k => (1 / w k)^p))
    (hb : ∀ u (t : Finset K), (∑ k ∈ t, w k * (c k u)^2) ≤ C * ‖u‖^2)
    (d : I → ℝ) (hd : ∀ i, HasSum (fun k => (c k (e i))^2) (d i)) :
    Summable (fun i => (d i)^p) := by
  have hs : Summable (fun k => (C / w k)^p) := by
    apply (hw'.mul_left (C^p)).congr
    intro k
    rw [← Real.mul_rpow hC.le (one_div_nonneg.mpr (hw k).le),← mul_div_assoc,mul_one]
  apply summable_of_sum_le (c := ∑' k, (C / w k)^p)
  · intro i
    exact Real.rpow_nonneg ((hd i).nonneg fun _ => sq_nonneg _) _
  intro s
  have h (i) : Tendsto (fun t : Finset K => (∑ k ∈ t, (c k (e i))^2)^p) atTop (𝓝 ((d i)^p)) :=
    Tendsto.rpow_const (show Tendsto (fun t : Finset K => ∑ k ∈ t, (c k (e i))^2) atTop
      (𝓝 (d i)) from hd i) (Or.inr (by linarith))
  exact le_of_tendsto_of_tendsto' (tendsto_finset_sum s (fun i _ => h i)) hs.hasSum
    (finite_trace hp hC he c w hw hb s)

end DiskDet.Sobolev.Spectral

