import DiskDet.BarrierTesting

/-! # The truncated integrals have a common mixed second moment limit -/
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

variable {f : Boundary → ℝ≥0∞}
def test (a b : ℝ) (l n : ℕ) (f : Boundary → ℝ≥0∞) (x : ℕ → ℝ) :=
  ∫⁻ z, G a b l n x z * f z ∂arcLaw

theorem test_meas (a b : ℝ) (l n : ℕ) (hf : Measurable f) :
    Measurable (test a b l n f) :=
  ((Gmeas a b l n).mul (hf.comp measurable_snd)).lintegral_prod_right

theorem test_bound (a b : ℝ) (l n : ℕ) (hf' : ∀ z, f z ≤ 1) (x : ℕ → ℝ) :
    test a b l n f x ≤ massAt a n x :=
  (lintegral_mono (μ := arcLaw) (fun z =>
    (show G a b l n x z * f z ≤ G a b l n x z from mul_le_of_le_one_right' (hf' z)))).trans
      (total_le a b l n x)

theorem test_finite (a b : ℝ) (l n : ℕ) (hf' : ∀ z, f z ≤ 1) (x : ℕ → ℝ) :
    test a b l n f x ≠ ⊤ :=
  ne_of_lt ((test_bound a b l n hf' x).trans_lt (measure_lt_top (approx a n x : Measure Boundary) _))

theorem product_test (a b : ℝ) (l n m : ℕ) (hf : Measurable f) (hf' : ∀ z, f z ≤ 1) :
    (∫⁻ x, test a b l n f x * test a b l m f x ∂Pstd) =
      ∫⁻ z, ∫⁻ y, momentTest a b l n m f z y ∂arcLaw ∂arcLaw := by
  let U := fun (i : ℕ) (x : ℕ → ℝ) (z : Boundary) => G a b l i x z * f z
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

def limitMoment (a b : ℝ) (l : ℕ) (f : Boundary → ℝ≥0∞) :=
  ∫⁻ z, ∫⁻ y, limitTest a b l f z y ∂arcLaw ∂arcLaw

theorem product_limit {a b : ℝ} (ha : 0 < a) (hab : a < b) {l : ℕ}
    (hl : pairTail a b l ≠ ⊤) (hf : Measurable f) (hf' : ∀ z, f z ≤ 1)
    {s t : ℕ → ℕ} (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop) :
    Tendsto (fun i => ∫⁻ x, test a b l (s i) f x * test a b l (t i) f x ∂Pstd)
      atTop (𝓝 (limitMoment a b l f)) := by
  simp_rw [product_test a b l _ _ hf hf']
  have hs' := tendsto_atTop_mono (f := s) (g := fun i => max (s i) l) (fun _ => le_max_left _ _) hs
  have ht' := tendsto_atTop_mono (f := t) (g := fun i => max (t i) l) (fun _ => le_max_left _ _) ht
  apply (test_limit ha hab hl hf hf' hs' ht' (fun _ => le_max_right _ _)
    (fun _ => le_max_right _ _)).congr'
  filter_upwards [Filter.tendsto_atTop.mp hs l,Filter.tendsto_atTop.mp ht l] with i hi hj
  rw [max_eq_left hi,max_eq_left hj]

theorem product_bound {a : ℝ} (ha : 0 < a) (b : ℝ) {l n m : ℕ}
    (hn : l ≤ n) (hm : l ≤ m) (hf : Measurable f) (hf' : ∀ z, f z ≤ 1) :
    (∫⁻ x, test a b l n f x * test a b l m f x ∂Pstd) ≤ pairTail a b l + farBound a l := by
  rw [product_test a b l n m hf hf']
  have h (z) := (lintegral_mono (μ := arcLaw) (test_le ha b hn hm hf' z)).trans
    (majorant_mean a b l z)
  simpa using (lintegral_mono (μ := arcLaw) (g := fun _ => pairTail a b l + farBound a l) h)

end Barrier

end Chart
end DiskDet.Sobolev

