import DiskDet.BarrierPoint

/-! # A uniform obstruction at finite radii

A mark on any extension of the Gaussian sequence leaves a positive
expected squared-distance cost. The proof only uses finite regularizations.
-/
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

theorem total_mean {a b : ℝ} (ha : 0 < a) (hab : a < b) (l n : ℕ) :
    1 ≤ (∫⁻ x, total a b l n x ∂Pstd) + lossTail a b l := by
  unfold total
  rw [lintegral_lintegral_swap (Gmeas a b l n).aemeasurable]
  have hm := (Gmeas a b l n).lintegral_prod_left (μ := Pstd)
  have h := lintegral_mono (μ := arcLaw) (f := fun _ => 1)
    (g := fun z => (∫⁻ x, G a b l n x z ∂Pstd) + lossTail a b l) (G_mean ha hab l n)
  rw [lintegral_add_right _ measurable_const] at h
  simpa using h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → (ℕ → ℝ)} {u : Ω → Boundary}

theorem expected_cost {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hy : MeasurePreserving Y P Pstd) (hu : Measurable u)
    {l n : ℕ} (hl : l ≤ n) {d : ℝ≥0∞}
    (hd : ∀ z, (∫⁻ p, distanceCost a n (Y p) (u p) z ∂P) ≤ d) :
    1 ≤ halfE + twoE * pairTail a b l + farFactor l * d + lossTail a b l := by
  have hm : Measurable (fun p : Ω × Boundary => distanceCost a n (Y p.1) (u p.1) p.2) := by
    have hw : Measurable (fun p : Ω × Boundary => W a n (Y p.1) p.2) := by
      change Measurable (Function.uncurry (W a n) ∘ fun p : Ω × Boundary => (Y p.1,p.2))
      exact (Wmeas _ _).comp ((hy.measurable.comp measurable_fst).prodMk measurable_snd)
    exact hw.ennreal_ofReal.mul (by fun_prop)
  have he : (∫⁻ p, ∫⁻ z, distanceCost a n (Y p) (u p) z ∂arcLaw ∂P) ≤ d := by
    rw [lintegral_lintegral_swap (f := fun p z => distanceCost a n (Y p) (u p) z) hm.aemeasurable]
    simpa using (lintegral_mono (μ := arcLaw) (g := fun _ => d) hd)
  have h := total_mean ha hab l n
  rw [← hy.lintegral_comp (total_meas a b l n)] at h
  apply h.trans
  refine add_le_add ?_ le_rfl
  apply le_trans (lintegral_mono (μ := P) (fun p => point_bound a b l n (Y p) (u p)))
  have hc : Measurable (fun p => closeMass a b l n (Y p)) :=
    (close_meas a b l n).comp hy.measurable
  rw [lintegral_add_left (measurable_const.add (measurable_const.mul hc)),
    lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_const_mul _ hc,hy.lintegral_comp (close_meas a b l n),
    lintegral_const_mul' _ _ (show farFactor l ≠ ⊤ from ENNReal.ofReal_ne_top)]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (close_mean ha b hl) (zero_le _)))
    (mul_le_mul_of_nonneg_left he (zero_le _))

theorem obstruction {a : ℝ} (ha : 0 < a) (ha' : a < 2)
    (hy : MeasurePreserving Y P Pstd) (hu : Measurable u)
    {d : ℕ → ℝ≥0∞} (hd : Tendsto d atTop (𝓝 0))
    (hb : ∀ n z, (∫⁻ p, distanceCost a n (Y p) (u p) z ∂P) ≤ d n) : False := by
  obtain ⟨b,hab,hb'⟩ := choose_barrier ha ha'
  have hf (l : ℕ) : 1 ≤ halfE + twoE * pairTail a b l + lossTail a b l := by
    have ht := ENNReal.Tendsto.const_mul (a := farFactor l) hd (Or.inr ENNReal.ofReal_ne_top)
    have hl := (ht.const_add (halfE + twoE * pairTail a b l)).add_const (lossTail a b l)
    rw [mul_zero,add_zero] at hl
    apply ge_of_tendsto hl
    filter_upwards [eventually_ge_atTop l] with n hn
    exact expected_cost ha hab hy hu hn (hb n)
  have ht := ENNReal.Tendsto.const_mul (a := twoE) (pair_zero hb') (Or.inr ENNReal.ofReal_ne_top)
  have hl := (ht.const_add halfE).add (loss_zero hab)
  rw [mul_zero,add_zero,add_zero] at hl
  have h := ge_of_tendsto hl (Eventually.of_forall hf)
  have hs : halfE < 1 := by
    unfold halfE
    rw [ENNReal.ofReal_lt_one]
    norm_num
  exact hs.not_ge h

end Barrier

end Chart
end DiskDet.Sobolev

