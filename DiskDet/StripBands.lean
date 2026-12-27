import DiskDet.StripSeries

/-! On each unit band, first integrate over the radial randomness.
No independence across bands, or even across times, is used. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

namespace Radius
variable {S T B : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace B]

structure Bands (S T B : Type*) [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace B] where
  lateral : ℕ → Kernel S B
  sf : ∀ k, IsSFiniteKernel (lateral k)
  radial : ℕ → T × B → Point
  meas : ∀ k, Measurable (radial k)

namespace Bands
variable (b : Bands S T B) (a : ℝ) (P : Measure S) (Q : Measure T)
attribute [local instance] sf

def density (k : ℕ) (z : T × B) := factor a (b.radial k z)

theorem density_meas (k : ℕ) : Measurable (b.density a k) :=
  (factor_meas a).comp (b.meas k)

def piece (k : ℕ) (x : S × T) : Measure B :=
  (b.lateral k x.1).withDensity (fun u => b.density a k (x.2,u))

theorem piece_meas (k : ℕ) : Measurable (b.piece a k) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let F : (S × T) × B → ℝ≥0∞ := fun z => s.indicator (fun u => b.density a k (z.1.2,u)) z.2
  have hf : Measurable F := by
    have ht : Measurable (fun z : (S × T) × B => b.density a k (z.1.2,z.2)) :=
      (b.density_meas a k).comp (measurable_fst.snd.prodMk measurable_snd)
    exact ht.indicator (hs.preimage measurable_snd)
  have hm := hf.lintegral_kernel_prod_right' (κ := (b.lateral k).comap Prod.fst measurable_fst)
  convert hm using 1
  funext x
  rw [piece,withDensity_apply _ hs,Kernel.comap_apply]
  exact (lintegral_indicator hs _).symm

theorem piece_mass (k : ℕ) (x : S × T) :
    b.piece a k x univ = ∫⁻ u, b.density a k (x.2,u) ∂(b.lateral k x.1) := by
  rw [piece,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]

def tail (N : ℕ) (x : S × T) := Measure.sum (fun k => b.piece a (k+N) x)

theorem tail_meas (N : ℕ) : Measurable (b.tail a N) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [tail,Measure.sum_apply _ hs]
  exact Measurable.ennreal_tsum (fun k => (Measure.measurable_coe hs).comp (b.piece_meas a (k+N)))

structure Estimate (M : ℝ≥0∞) : Prop where
  shape : ∀ k : ℕ, ∀ᵐ y ∂P, ∀ᵐ u ∂(b.lateral k y), ∃ (m : ℝ) (v : ℝ≥0),
    2 * (k:ℝ) ≤ v ∧ MeasurePreserving (fun t => b.radial k (t,u)) Q (law m v)
  moment : ∀ k, (∫⁻ y, b.lateral k y univ ^ (3/4:ℝ) ∂P) ≤ M

variable [IsProbabilityMeasure Q] {M : ℝ≥0∞}

theorem band_moment (ha : 1 ≤ a) (h : b.Estimate P Q M) (k : ℕ) :
    (∫⁻ x, b.piece a k x univ ^ (3/4:ℝ) ∂P.prod Q) ≤ cost M k := by
  have hm : Measurable (fun x => b.piece a k x univ) := (Measure.measurable_coe MeasurableSet.univ).comp (b.piece_meas a k)
  rw [lintegral_prod _ (hm.pow_const (3/4:ℝ)).aemeasurable]
  refine le_trans (b := ∫⁻ y, (bound k)^(3/4:ℝ) * b.lateral k y univ ^ (3/4:ℝ) ∂P) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [h.shape k] with y hy
    refine (fractional_mean Q (f := fun t => b.piece a k (y,t) univ)
      (hm.comp measurable_prodMk_left)).trans ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    simp only [piece_mass]
    rw [lintegral_lintegral_swap (f := fun t u => b.density a k (t,u)) (b.density_meas a k).aemeasurable,← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [hy] with u hu
    obtain ⟨m,v,hv,hg⟩ := hu
    exact (hg.lintegral_comp (factor_meas a)).le.trans (radial_bound m ha k v hv)
  · rw [lintegral_const_mul _ (((b.lateral k).measurable_coe MeasurableSet.univ).pow_const _)]
    exact mul_le_mul_of_nonneg_left (h.moment k) (zero_le _)

theorem tail_moment (ha : 1 ≤ a) (h : b.Estimate P Q M) (N : ℕ) :
    (∫⁻ x, b.tail a N x univ ^ (3/4:ℝ) ∂P.prod Q) ≤ ∑' k, cost M (k+N) := by
  simp only [tail,Measure.sum_apply _ MeasurableSet.univ]
  exact series_bound (P.prod Q) (F := fun k x => b.piece a k x univ)
    (fun k => (Measure.measurable_coe MeasurableSet.univ).comp (b.piece_meas a k))
    (b.band_moment a P Q ha h) N

theorem finite_ae (ha : 1 ≤ a) (h : b.Estimate P Q M) (hM : M ≠ ∞) :
    ∀ᵐ x ∂P.prod Q, IsFiniteMeasure (b.tail a 0 x) := by
  have hm := (Measure.measurable_coe MeasurableSet.univ).comp (b.tail_meas a 0)
  have ht := (b.tail_moment a P Q ha h 0).trans_lt (lt_top_iff_ne_top.mpr (cost_finite hM))
  filter_upwards [ae_lt_top (hm.pow_const (3/4:ℝ)) ht.ne] with x hx
  constructor
  by_contra! he
  exact hx.ne ((ENNReal.rpow_eq_top_iff).mpr (.inr ⟨top_unique he,by norm_num⟩))

end Bands
end Radius
end DiskDet.TripleAction.Strip
