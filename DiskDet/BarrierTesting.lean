import DiskDet.BarrierMajorant
import DiskDet.BarrierCorrelation

/-! # Mixed moment convergence against bounded nonnegative tests -/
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

theorem diffuse (z : Boundary) : ∀ᵐ y ∂arcLaw, z ≠ y := by
  have h : arcLaw {z} = 0 := by
    refine le_antisymm ((measure_mono ?_).trans ((arc_bound z 0).trans (by simp))) (zero_le _)
    rintro y (rfl : y = z)
    change ‖y.val-y.val‖ ≤ 0
    simp
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with y hy
  exact fun e => hy (Set.mem_singleton_iff.mpr e.symm)

variable {f : Boundary → ℝ≥0∞}

def moment (a b : ℝ) (l n m : ℕ) (z y : Boundary) :=
  ∫⁻ x, G a b l n x z * G a b l m x y ∂Pstd

theorem moment_meas (a b : ℝ) (l n m : ℕ) :
    Measurable (Function.uncurry (moment a b l n m)) := by
  have h (i : ℕ) (π : Boundary × Boundary → Boundary) (hπ : Measurable π) :
      Measurable (fun p : (Boundary × Boundary) × (ℕ → ℝ) => G a b l i p.2 (π p.1)) := by
    change Measurable (Function.uncurry (G a b l i) ∘
      (fun p : (Boundary × Boundary) × (ℕ → ℝ) => (p.2,π p.1)))
    exact (Gmeas _ _ _ _).comp (measurable_snd.prodMk (hπ.comp measurable_fst))
  exact ((h n Prod.fst measurable_fst).mul (h m Prod.snd measurable_snd)).lintegral_prod_right

def momentTest (a b : ℝ) (l n m : ℕ) (f : Boundary → ℝ≥0∞) (z y : Boundary) :=
  moment a b l n m z y * (f z * f y)

theorem momentTest_meas (a b : ℝ) (l n m : ℕ) (hf : Measurable f) :
    Measurable (Function.uncurry (momentTest a b l n m f)) :=
  (moment_meas a b l n m).mul ((hf.comp measurable_fst).mul (hf.comp measurable_snd))

def limitTest (a b : ℝ) (l : ℕ) (f : Boundary → ℝ≥0∞) (z y : Boundary) :=
  correlation a b l z y * (f z * f y)

theorem test_le {a : ℝ} (ha : 0 < a) (b : ℝ) {l n m : ℕ} (hn : l ≤ n) (hm : l ≤ m)
    (hf' : ∀ z, f z ≤ 1) (z y : Boundary) :
    momentTest a b l n m f z y ≤ majorant a b l z y := by
  unfold momentTest
  have h1 : f z * f y ≤ 1 := mul_le_one' (hf' z) (hf' y)
  exact (mul_le_of_le_one_right' h1).trans (mixed_majorant ha b hn hm z y)

theorem test_limit {a b : ℝ} (ha : 0 < a) (hab : a < b) {l : ℕ}
    (hl : pairTail a b l ≠ ⊤) (hf : Measurable f) (hf' : ∀ z, f z ≤ 1)
    {s t : ℕ → ℕ} (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop)
    (hs' : ∀ i, l ≤ s i) (ht' : ∀ i, l ≤ t i) :
    Tendsto (fun i => ∫⁻ z, ∫⁻ y, momentTest a b l (s i) (t i) f z y ∂arcLaw ∂arcLaw)
      atTop (𝓝 (∫⁻ z, ∫⁻ y, limitTest a b l f z y ∂arcLaw ∂arcLaw)) := by
  have hfin : pairTail a b l + farBound a l ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hl,ENNReal.ofReal_ne_top⟩
  refine tendsto_lintegral_of_dominated_convergence (fun _ => pairTail a b l + farBound a l)
    (fun i => (momentTest_meas a b l (s i) (t i) hf).lintegral_prod_right)
    (fun i => ae_of_all _ fun z => (lintegral_mono
      (test_le ha b (hs' i) (ht' i) hf' z)).trans (majorant_mean a b l z)) (by simpa using hfin) ?_
  apply ae_of_all
  intro z
  have hm (i) : Measurable (momentTest a b l (s i) (t i) f z) := by
    change Measurable (Function.uncurry (momentTest a b l (s i) (t i) f) ∘ fun y => (z,y))
    exact (momentTest_meas _ _ _ _ _ hf).comp (measurable_const.prodMk measurable_id)
  refine tendsto_lintegral_of_dominated_convergence (majorant a b l z) hm
    (fun i => ae_of_all _ (test_le ha b (hs' i) (ht' i) hf' z))
    (ne_of_lt ((majorant_mean a b l z).trans_lt (lt_top_iff_ne_top.mpr hfin))) ?_
  filter_upwards [diffuse z] with y hy
  have h1 : f z * f y ≤ 1 := mul_le_one' (hf' z) (hf' y)
  exact ENNReal.Tendsto.mul_const (correlation_limit ha hab l hy hs ht)
    (Or.inr (ne_of_lt (h1.trans_lt ENNReal.one_lt_top)))

end Barrier

end Chart
end DiskDet.Sobolev

