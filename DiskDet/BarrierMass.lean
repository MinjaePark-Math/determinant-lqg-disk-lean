import DiskDet.BarrierSecond

/-! # Preservation of expected mass in subcritical limits

The integrated loss of the barrier is small. For each sufficiently late
starting level the surviving mass has a uniformly bounded second moment.
Together these imply that every almost sure subsequential limit of total
masses has expectation one.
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

def approx (a : ℝ) (n : ℕ) := radialMeasure arcLaw a (Rpos n) (Rlt n)
def massAt (a : ℝ) (n : ℕ) (x : ℕ → ℝ) := (approx a n x : Measure Boundary) univ

theorem meas_massAt (a : ℝ) (n : ℕ) : Measurable (massAt a n) :=
  (Measure.measurable_coe MeasurableSet.univ).comp
    (measurable_radialMeasure arcLaw a (Rpos n) (Rlt n))

theorem mean_massAt (a : ℝ) (n : ℕ) : (∫⁻ x, massAt a n x ∂Pstd) = 1 :=
  (expected_measure arcLaw a (Rpos n) (Rlt n) MeasurableSet.univ).trans measure_univ

theorem total_le (a b : ℝ) (l n : ℕ) (x : ℕ → ℝ) : total a b l n x ≤ massAt a n x := by
  change total a b l n x ≤ (arcLaw.withDensity (fun z => ENNReal.ofReal (W a n x z))) univ
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact lintegral_mono (G_le a b l n x)

theorem clipped {u v t : ℝ≥0∞} (hu : u ≤ v) (ht : t ≠ 0) (ht' : t ≠ ⊤) :
    u ≤ min v t + t⁻¹ * (u * u) := by
  rcases le_total u t with h|h
  · exact le_add_right (le_min hu h)
  apply le_add_left
  rw [← mul_assoc]
  have he : 1 ≤ t⁻¹ * u := by
    rw [← ENNReal.inv_mul_cancel ht ht']
    gcongr
  exact le_mul_of_one_le_left' he

theorem clipped_mass {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {l n : ℕ} (hl : l ≤ n) {t : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ⊤) :
    1 ≤ (∫⁻ x, min (massAt a n x) t ∂Pstd) +
      t⁻¹ * (pairTail a b l + farBound a l) + lossTail a b l := by
  apply (total_mean ha hab l n).trans
  refine add_le_add ?_ le_rfl
  apply le_trans (lintegral_mono (μ := Pstd) fun x => clipped (total_le a b l n x) ht ht')
  rw [lintegral_add_left ((meas_massAt a n).min measurable_const),
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr ht)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (total_second ha b hl) (zero_le _))

theorem mass_mean {a : ℝ} (ha : 0 < a) (ha' : a < 2) {s : ℕ → ℕ}
    (hs : Tendsto s atTop atTop) {M : (ℕ → ℝ) → ℝ≥0∞}
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => massAt a (s i) x) atTop (𝓝 (M x))) :
    (∫⁻ x, M x ∂Pstd) = 1 := by
  apply le_antisymm
  · have hf := lintegral_liminf_le (μ := Pstd) (fun i => meas_massAt a (s i))
    simp only [mean_massAt,liminf_const] at hf
    apply le_trans _ hf
    apply lintegral_mono_ae
    filter_upwards [hl] with x hx
    exact hx.liminf_eq.ge
  obtain ⟨b,hab,hb⟩ := choose_barrier ha ha'
  have ht := (loss_zero hab).const_add (∫⁻ x, M x ∂Pstd)
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [(pair_zero hb).eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ⊤ from bot_lt_top))]
    with l hfin
  have he : pairTail a b l + farBound a l ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ne_of_lt hfin,ENNReal.ofReal_ne_top⟩
  have hc := ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr he)
  have hk := (hc.const_add (∫⁻ x, M x ∂Pstd)).add_const (lossTail a b l)
  rw [zero_mul,add_zero] at hk
  apply ge_of_tendsto hk
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with t ht
  have hm : Tendsto (fun i => ∫⁻ x, min (massAt a (s i) x) (t : ℝ≥0∞) ∂Pstd)
      atTop (𝓝 (∫⁻ x, min (M x) (t : ℝ≥0∞) ∂Pstd)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (t : ℝ≥0∞))
      (fun i => (meas_massAt a (s i)).min measurable_const)
      (fun _ => ae_of_all _ fun _ => min_le_right _ _) (by simp) ?_
    filter_upwards [hl] with x hx
    exact hx.min tendsto_const_nhds
  have hj := (hm.add_const ((t : ℝ≥0∞)⁻¹ * (pairTail a b l + farBound a l))).add_const
    (lossTail a b l)
  have hh := ge_of_tendsto hj ((Filter.tendsto_atTop.mp hs l).mono fun i hi =>
    clipped_mass ha hab hi (by exact_mod_cast ht.ne') (by simp))
  exact hh.trans (add_le_add (add_le_add (lintegral_mono (fun _ => min_le_left _ _)) le_rfl) le_rfl)

end Barrier

end Chart
end DiskDet.Sobolev

