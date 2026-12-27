import DiskDet.SemicircleCrossFatou

/-! # Transport of the retained radial second moment to a compact real interval -/
open MeasureTheory Filter Topology Set Real
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding Barrier
local notation "Ω" => FreeSample
local notation "Pstd" => Loops.coordinateLaw 1
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 110000
variable (B : SmoothBasis) {a b C : ℝ} {l : ℕ}
variable {g : Boundary → ℝ≥0∞} {m : ℕ → ℕ} {u : ℕ → ℝ}

def chartWindow (C : ℝ) : Set Boundary :=
  (fun z : Boundary => (CayleyKernel.f z.val).re) ⁻¹' Ioc (-C) C

theorem chartWindow_meas (C : ℝ) : MeasurableSet (chartWindow C) := by
  have hm : Measurable (fun z : Boundary => (CayleyKernel.f z.val).re) := by
    unfold CayleyKernel.f MobiusChart.cayley
    fun_prop
  exact hm measurableSet_Ioc

theorem edge_window (C x : ℝ) : edge x ∈ chartWindow C ↔ x ∈ Ioc (-C) C := by
  change (CayleyKernel.f (chart x)).re ∈ Ioc (-C) C ↔ _
  rw [inverse_chart (by simp),Complex.ofReal_re]

theorem window_unit (C : ℝ) (hg : ∀ z, g z ≤ 1) (z : Boundary) :
    (chartWindow C).indicator g z ≤ 1 := by
  by_cases h : z ∈ chartWindow C <;> simp [h,hg z]

def edgeTest (g : Boundary → ℝ≥0∞) := jacTest (g ∘ edge)

theorem edgeTest_meas (hg : Measurable g) : Measurable (edgeTest g) :=
  jacTest_meas (hg.comp edge_cont.measurable)

theorem edgeTest_unit (hg : ∀ z, g z ≤ 1) (x : ℝ) : edgeTest g x ≤ 1 :=
  jacTest_unit (fun y => hg (edge y)) x

include B in
theorem window_integral (C : ℝ) (g F : Boundary → ℝ≥0∞) :
    (∫⁻ z, F z * (chartWindow C).indicator g z ∂arcLaw) =
      ∫⁻ x, F (edge x) * edgeTest g x ∂segment C := by
  have he : MeasurableEmbedding edge := edge_cont.measurable.measurableEmbedding
    (fun _ _ h => by_contra fun hn => edge_distinct hn h)
  rw [← lineLaw_map B, he.lintegral_map,lineLaw,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ jac_cont.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),segment,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro x
  by_cases h : x ∈ Ioc (-C) C <;> simp [edge_window,h,edgeTest,jacTest,mul_left_comm]

include B in
theorem window_target (ha : 0 < a) (hab : a < b) (C : ℝ) (l : ℕ)
    (hg : Measurable g) (hg' : ∀ z, g z ≤ 1) :
    limitMoment a b l ((chartWindow C).indicator g) =
      retainedTarget a b C l (edgeTest g) := by
  let K := correlation a b l
  let f := (chartWindow C).indicator g
  have hi (z) : (∫⁻ w, K z w * (f z * f w) ∂arcLaw) =
      (∫⁻ w, K z w * f w ∂arcLaw) * f z := by
    have hz : f z ≠ ⊤ := ((window_unit C hg' z).trans_lt ENNReal.one_lt_top).ne
    rw [← lintegral_mul_const' _ _ hz]
    simp_rw [mul_comm (f z) _,mul_assoc]
  have hu (i : ℕ) : Measurable (fun p : ℝ × ℝ => moment a b l i i (edge p.1) (edge p.2)) :=
    by
      have hh : Measurable (fun p : ℝ × ℝ => (edge p.1, edge p.2)) :=
        (edge_cont.measurable.comp measurable_fst).prodMk (edge_cont.measurable.comp measurable_snd)
      simpa only [Function.comp_def,Function.uncurry] using (Barrier.moment_meas a b l i i).comp hh
  have hK : AEMeasurable (fun p : ℝ × ℝ => K (edge p.1) (edge p.2)) (area C) := by
    refine aemeasurable_of_tendsto_metrizable_ae atTop (fun i => (hu i).aemeasurable) ?_
    filter_upwards [good_pair C] with p hp
    exact Barrier.correlation_limit ha hab l (edge_distinct hp.2.2) tendsto_id tendsto_id
  change (∫⁻ z, ∫⁻ w, K z w * (f z * f w) ∂arcLaw ∂arcLaw) = _
  simp_rw [hi]
  have hf := edgeTest_meas hg
  have hp : AEMeasurable (fun p : ℝ × ℝ => correlation a b l (edge p.1) (edge p.2) *
      (edgeTest g p.1 * edgeTest g p.2)) ((segment C).prod (segment C)) :=
    hK.mul ((hf.comp measurable_fst).mul (hf.comp measurable_snd)).aemeasurable
  unfold retainedTarget area
  rw [window_integral B C g (fun z => ∫⁻ w, K z w * f w ∂arcLaw),
    lintegral_prod _ hp]
  apply lintegral_congr
  intro x
  unfold f
  rw [window_integral B,← lintegral_mul_const' _ _ ((edgeTest_unit hg' x).trans_lt ENNReal.one_lt_top).ne]
  simp_rw [mul_comm (edgeTest g x) _,mul_assoc]
  rfl

include B in
theorem radialSegment_eq (a b C : ℝ) (l n : ℕ) (g : Boundary → ℝ≥0∞) (ω : Ω) :
    radialSegment a b C l n (edgeTest g) ω =
      Barrier.test a b l n ((chartWindow C).indicator g) ω.2 :=
  (window_integral B C g (G a b l n ω.2)).symm

include B in
theorem radialSegment_limit (ha : 0 < a) (hab : a < b) (C : ℝ) (hl : pairTail a b l ≠ ⊤)
    (hg : Measurable g) (hg' : ∀ z, g z ≤ 1) (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => ∫⁻ ω, radialSegment a b C l (m i) (edgeTest g) ω *
      radialSegment a b C l (m i) (edgeTest g) ω ∂freeSource) atTop
      (𝓝 (retainedTarget a b C l (edgeTest g))) := by
  have hf := hg.indicator (chartWindow_meas C)
  rw [← window_target B ha hab C l hg hg']
  refine (Barrier.product_limit ha hab hl hf (window_unit C hg') hm hm).congr' ?_
  apply Eventually.of_forall
  intro i
  simp_rw [radialSegment_eq B]
  have ht := Barrier.test_meas a b l (m i) hf
  exact (measurePreserving_snd.lintegral_comp (ht.mul ht)).symm

end DiskDet.Semicircle
end
