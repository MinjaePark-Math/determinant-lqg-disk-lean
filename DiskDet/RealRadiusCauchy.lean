import DiskDet.RealLoss
import DiskDet.RealTesting

/-! # Cauchy estimates for pairs of arbitrary approaching radii -/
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

namespace Arbitrary

variable {f : Boundary → ℝ≥0∞}
theorem product_test (a b : ℝ) (l : ℕ) (n m : Radius) (hf : Measurable f) (hf' : ∀ z, f z ≤ 1) :
    (∫⁻ x, test a b l n f x * test a b l m f x ∂Pstd) =
      ∫⁻ z, ∫⁻ y, momentTest a b l n m f z y ∂arcLaw ∂arcLaw := by
  let U := fun (i : Radius) (x : ℕ → ℝ) (z : Boundary) => G a b l i x z * f z
  have hu (i) : Measurable (Function.uncurry (U i)) :=
    (Gmeas a b l i).mul (hf.comp measurable_snd)
  have hu' (i) (x) : Measurable (U i x) := by
    change Measurable (Function.uncurry (U i) ∘ fun z => (x,z))
    exact (hu i).comp (measurable_const.prodMk measurable_id)
  let T := fun (x : ℕ → ℝ) (p : Boundary × Boundary) => U n x p.1 * U m x p.2
  have hT : Measurable (Function.uncurry T) := by
    change Measurable ((Function.uncurry (U n) ∘
      (fun p : (ℕ → ℝ) × Boundary × Boundary => (p.1,p.2.1))) *
      (Function.uncurry (U m) ∘ fun p => (p.1,p.2.2)))
    exact ((hu n).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      ((hu m).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have he (x) : test a b l n f x * test a b l m f x =
      ∫⁻ p, T x p ∂arcLaw.prod arcLaw :=
    (lintegral_prod_mul (hu' n x).aemeasurable (hu' m x).aemeasurable).symm
  simp_rw [he]
  rw [lintegral_lintegral_swap hT.aemeasurable]
  refine Eq.trans ?_ (lintegral_prod (Function.uncurry (momentTest a b l n m f))
      (momentTest_meas a b l n m hf).aemeasurable)
  apply lintegral_congr_ae
  apply ae_of_all
  intro p
  have hc : f p.1 * f p.2 ≠ ⊤ :=
    ne_of_lt ((mul_le_one' (hf' _) (hf' _)).trans_lt ENNReal.one_lt_top)
  change (∫⁻ x, T x p ∂Pstd) = momentTest a b l n m f p.1 p.2
  rw [momentTest,moment,← lintegral_mul_const' _ _ hc]
  apply lintegral_congr_ae
  exact ae_of_all _ fun x => mul_mul_mul_comm _ _ _ _

theorem product_limit {a b : ℝ} (ha : 0 < a) (hab : a < b) {l : ℕ}
    (hl : pairTail a b l ≠ ⊤) (hf : Measurable f) (hf' : ∀ z, f z ≤ 1)
    {s t : ℕ → Radius} (hs : nearOne s) (ht : nearOne t) :
    Tendsto (fun i => ∫⁻ x, test a b l (s i) f x * test a b l (t i) f x ∂Pstd)
      atTop (𝓝 (limitMoment a b l f)) := by
  simp_rw [product_test a b l _ _ hf hf']
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((width_top hs l).and (width_top ht l))
  have h1 : nearOne (fun i => s (i+N)) := (tendsto_add_atTop_iff_nat N).mpr hs
  have h2 : nearOne (fun i => t (i+N)) := (tendsto_add_atTop_iff_nat N).mpr ht
  apply (tendsto_add_atTop_iff_nat N).mp
  exact test_limit ha hab hl hf hf' h1 h2 (fun i => (hN (i+N) (by omega)).1)
    (fun i => (hN (i+N) (by omega)).2)

theorem product_bound {a : ℝ} (ha : 0 < a) (b : ℝ) {l : ℕ} {n m : Radius}
    (hn : width n ≤ delta l) (hm : width m ≤ delta l) (hf : Measurable f) (hf' : ∀ z, f z ≤ 1) :
    (∫⁻ x, test a b l n f x * test a b l m f x ∂Pstd) ≤ pairTail a b l + farBound a l := by
  rw [product_test a b l n m hf hf']
  have h (z) := (lintegral_mono (μ := arcLaw) (test_le ha b hn hm hf' z)).trans
    (majorant_mean a b l z)
  simpa using (lintegral_mono (μ := arcLaw) (g := fun _ => pairTail a b l + farBound a l) h)


def productMean (a b : ℝ) (l : ℕ) (n m : Radius) (f : Boundary → ℝ≥0∞) :=
  ∫⁻ x, test a b l n f x * test a b l m f x ∂Pstd

theorem gap_identity {a : ℝ} (ha : 0 < a) (b : ℝ) {l : ℕ} {n m : Radius}
    (hl : pairTail a b l ≠ ⊤) (hn : width n ≤ delta l) (hm : width m ≤ delta l)
    (hf : Measurable f) (hf' : ∀ z, f z ≤ 1) :
    (∫⁻ x, gapSq (test a b l n f x) (test a b l m f x) ∂Pstd) =
      (productMean a b l n n f + productMean a b l m m f) -
      (productMean a b l n m f + productMean a b l n m f) := by
  have he : productMean a b l n m f ≠ ⊤ :=
    ne_of_lt ((product_bound ha b hn hm hf hf').trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨hl,ENNReal.ofReal_ne_top⟩)))
  have hu := test_meas a b l n hf
  have hv := test_meas a b l m hf
  have hi := lintegral_congr_ae (μ := Pstd) (ae_of_all _ fun x =>
    gap_decomp (test_finite a b l n hf' x) (test_finite a b l m hf' x))
  rw [lintegral_add_right _ ((hu.mul hv).add (hu.mul hv)),
    lintegral_add_left (hu.mul hv),lintegral_add_left (hu.mul hu)] at hi
  unfold productMean at he ⊢
  rw [← hi,ENNReal.add_sub_cancel_right (ENNReal.add_ne_top.mpr ⟨he,he⟩)]

theorem gap_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) {l : ℕ}
    (hl : pairTail a b l ≠ ⊤) (hf : Measurable f) (hf' : ∀ z, f z ≤ 1)
    {s t : ℕ → Radius} (hs : nearOne s) (ht : nearOne t) :
    Tendsto (fun i => ∫⁻ x, gapSq (test a b l (s i) f x) (test a b l (t i) f x) ∂Pstd)
      atTop (𝓝 0) := by
  have hst := product_limit ha hab hl hf hf' hs ht
  have hss := product_limit ha hab hl hf hf' hs hs
  have htt := product_limit ha hab hl hf hf' ht ht
  have hb : limitMoment a b l f ≤ pairTail a b l + farBound a l := by
    apply le_of_tendsto hst
    filter_upwards [width_top hs l,width_top ht l] with i hi hj
    exact product_bound ha b hi hj hf hf'
  have he := ne_of_lt (hb.trans_lt (lt_top_iff_ne_top.mpr
    (ENNReal.add_ne_top.mpr ⟨hl,ENNReal.ofReal_ne_top⟩)))
  have hz := ENNReal.Tendsto.sub (hss.add htt) (hst.add hst)
    (Or.inl (ENNReal.add_ne_top.mpr ⟨he,he⟩))
  rw [tsub_self] at hz
  apply hz.congr'
  filter_upwards [width_top hs l,width_top ht l] with i hi hj
  exact (gap_identity ha b hl hi hj hf hf').symm


theorem retained_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) {l : ℕ}
    (hl : pairTail a b l ≠ ⊤) (hf : Measurable f) (hf' : ∀ z, f z ≤ 1)
    {s t : ℕ → Radius} (hs : nearOne s) (ht : nearOne t) :
    Tendsto (fun i => ∫⁻ x, edist (retained a b l (s i) f x)
      (retained a b l (t i) f x) ∂Pstd) atTop (𝓝 0) := by
  rw [← limsup_zero]
  apply le_antisymm _ (zero_le _)
  have hpos := ENNReal.tendsto_ofReal
    (show Tendsto (fun n => (scale n)⁻¹) atTop (𝓝 0) from scale_top.inv_tendsto_atTop)
  rw [ENNReal.ofReal_zero] at hpos
  apply ge_of_tendsto hpos
  apply Eventually.of_forall
  intro n
  let ε := (scale n)⁻¹
  have hp : 0 < ε := inv_pos.mpr (scale_pos _)
  have hz := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ε⁻¹) (gap_zero ha hab hl hf hf' hs ht)
    (Or.inr ENNReal.ofReal_ne_top)
  have he := (hz.const_add (ENNReal.ofReal ε)).limsup_eq
  rw [mul_zero, add_zero] at he
  apply le_trans _ he.le
  refine limsup_le_limsup ?_
  apply Eventually.of_forall
  intro i
  have h := lintegral_mono (μ := Pstd) (fun x =>
    dist_estimate (test a b l (s i) f x) (test a b l (t i) f x) hp)
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  exact h

theorem mean_cauchy {a : ℝ} (ha : 0 < a) (ha' : a < 2) (hf : Measurable f) (hf' : ∀ z, f z ≤ 1)
    {s t : ℕ → Radius} (hs : nearOne s) (ht : nearOne t) :
    Tendsto (fun i => ∫⁻ x, edist (reading a (s i) f x) (reading a (t i) f x) ∂Pstd)
      atTop (𝓝 0) := by
  obtain ⟨b,hab,hb⟩ := choose_barrier ha ha'
  rw [← limsup_zero]
  apply le_antisymm _ (zero_le _)
  have hz := (loss_zero hab).add (loss_zero hab)
  rw [zero_add] at hz
  apply ge_of_tendsto hz
  filter_upwards [(pair_zero hb).eventually_ne (show (0 : ℝ≥0∞) ≠ ⊤ by simp)] with l hl
  have hh := retained_zero ha hab hl hf hf' hs ht
  have he := ((hh.const_add (lossTail a b l)).add_const (lossTail a b l)).limsup_eq
  rw [add_zero] at he
  apply le_trans _ he.le
  refine limsup_le_limsup ?_
  apply Eventually.of_forall
  intro i
  let U := reading a (s i) f
  let V := reading a (t i) f
  let u := retained a b l (s i) f
  let v := retained a b l (t i) f
  have h (x) : edist (U x) (V x) ≤ edist (U x) (u x) + edist (u x) (v x) + edist (V x) (v x) := by
    rw [edist_comm (V x) (v x)]
    exact (edist_triangle _ (v x) _).trans (add_le_add (edist_triangle _ (u x) _) le_rfl)
  have hU : Measurable U := (raw_meas a (s i) hf).ennreal_toReal
  have hV : Measurable V := (raw_meas a (t i) hf).ennreal_toReal
  have hu : Measurable u := (test_meas a b l (s i) hf).ennreal_toReal
  have hv : Measurable v := (test_meas a b l (t i) hf).ennreal_toReal
  apply le_trans (lintegral_mono (μ := Pstd) h)
  rw [lintegral_add_right _ (hV.edist hv),lintegral_add_left (hU.edist hu)]
  exact add_le_add (add_le_add (close_expected ha hab l (s i) hf hf') le_rfl)
    (close_expected ha hab l (t i) hf hf')



end Arbitrary

end Barrier

end Chart
end DiskDet.Sobolev

