import DiskDet.FrostmanPrice

/-! # Deleting the centers of heavy arcs at each retained scale -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open HarmonicMass HalfPlane
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] prob_std

variable (c : Chart) {ι : Type} [Fintype ι]

open UniformEmbedding ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Barrier

namespace Frostman

def cut (a b : ℝ) (k n : ℕ) (x : ℕ → ℝ) := arcLaw.withDensity (G a b k n x)

theorem cut_le (a b : ℝ) (k n : ℕ) (x : ℕ → ℝ) :
    cut a b k n x ≤ (approx a n x : Measure Boundary) :=
  withDensity_mono (ae_of_all _ (G_le a b k n x))

instance cut_finite (a b : ℝ) (k n : ℕ) (x : ℕ → ℝ) :
    IsFiniteMeasure (cut a b k n x) :=
  isFiniteMeasure_of_le _ (cut_le a b k n x)

theorem cut_mono (a b : ℝ) {l k : ℕ} (h : l ≤ k) (n : ℕ) (x : ℕ → ℝ) :
    cut a b l n x ≤ cut a b k n x := by
  apply withDensity_mono
  apply ae_of_all
  intro z
  by_cases hl : keep b l x z
  · have hk : keep b k x z := fun j hj => hl j (h.trans hj)
    simp [G,hl,hk]
  · simp [G,hl]

theorem local_meas (μ : Measure Boundary) [IsFiniteMeasure μ] (k : ℕ) :
    Measurable (fun z : Boundary => μ (arc z (delta k))) := by
  let U := {p : Boundary × Boundary | ‖p.2.val - p.1.val‖ ≤ delta k}
  have hu : MeasurableSet U := measurableSet_le (by fun_prop) measurable_const
  have e (z : Boundary) : μ (arc z (delta k)) =
      ∫⁻ y, U.indicator (fun _ => (1 : ℝ≥0∞)) (z,y) ∂μ := by
    change μ _ = ∫⁻ y, (arc z (delta k)).indicator (fun _ => (1 : ℝ≥0∞)) y ∂μ
    rw [lintegral_indicator (measurable_arc _ _),setLIntegral_const,one_mul]
  simp_rw [e]
  apply Measurable.lintegral_prod_right
  exact measurable_const.indicator hu

theorem close_eq (a b : ℝ) (k n : ℕ) (x : ℕ → ℝ) :
    (∫⁻ z : Boundary, cut a b k n x (arc z (delta k)) ∂cut a b k n x) =
      closeMass a b k n x := by
  have hg : Measurable (G a b k n x) := by
    change Measurable (Function.uncurry (G a b k n) ∘ (fun z => (x,z)))
    exact (Gmeas a b k n).comp (measurable_const.prodMk measurable_id)
  haveI : IsFiniteMeasure (arcLaw.withDensity (G a b k n x)) := cut_finite a b k n x
  rw [cut,lintegral_withDensity_eq_lintegral_mul _ hg (local_meas _ k)]
  apply lintegral_congr
  intro z
  rw [Pi.mul_apply,withDensity_apply _ (measurable_arc _ _),← lintegral_indicator (measurable_arc _ _),
    ← lintegral_const_mul _ (hg.indicator (measurable_arc _ _))]
  apply lintegral_congr
  intro y
  simp only [pairs,indicator,arc,mem_setOf_eq,norm_sub_rev y.val z.val]
  split <;> simp

def heavy (a b d : ℝ) (k n : ℕ) (x : ℕ → ℝ) : Set Boundary :=
  if k ≤ n then {z : Boundary | (price d k)⁻¹ ≤ cut a b k n x (arc z (delta k))} else ∅

theorem heavy_le (a b d : ℝ) {l k : ℕ} (h : l ≤ k) (n : ℕ) (x : ℕ → ℝ) :
    cut a b l n x (heavy a b d k n x) ≤ charge a b d k n x := by
  by_cases hn : k ≤ n
  · rw [heavy,if_pos hn,charge,if_pos hn]
    apply (Measure.le_iff'.mp (cut_mono a b h n x) _).trans
    have ht := meas_ge_le_lintegral_div (μ := cut a b k n x)
      (local_meas (cut a b k n x) k).aemeasurable
      (ENNReal.inv_ne_zero.mpr (price_finite d k))
      (ENNReal.inv_ne_top.mpr (price_pos d k).ne')
    rw [close_eq,div_eq_mul_inv,_root_.inv_inv,mul_comm] at ht
    exact ht
  · simp [heavy,hn]

end Frostman

end Barrier

end Chart
end DiskDet.Sobolev

