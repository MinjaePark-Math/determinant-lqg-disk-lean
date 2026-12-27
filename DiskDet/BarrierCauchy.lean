import DiskDet.BarrierIntegral

/-! # Mean-square Cauchy estimates for the truncated test integrals -/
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
def gapSq (u v : ℝ≥0∞) := ENNReal.ofReal ((u.toReal - v.toReal)^2)

theorem gap_decomp {u v : ℝ≥0∞} (hu : u ≠ ⊤) (hv : v ≠ ⊤) :
    gapSq u v + (u*v + u*v) = u*u + v*v := by
  have he : (u.toReal-v.toReal)^2 + (u.toReal*v.toReal + u.toReal*v.toReal) =
      u.toReal*u.toReal + v.toReal*v.toReal := by ring
  have h := congrArg ENNReal.ofReal he
  simp only [ENNReal.ofReal_add (sq_nonneg _) (by positivity : 0 ≤ u.toReal*v.toReal +
    u.toReal*v.toReal),ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hu,ENNReal.ofReal_toReal hv] at h
  exact h

def productMean (a b : ℝ) (l n m : ℕ) (f : Boundary → ℝ≥0∞) :=
  ∫⁻ x, test a b l n f x * test a b l m f x ∂Pstd

theorem gap_identity {a : ℝ} (ha : 0 < a) (b : ℝ) {l n m : ℕ}
    (hl : pairTail a b l ≠ ⊤) (hn : l ≤ n) (hm : l ≤ m)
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
    {s t : ℕ → ℕ} (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop) :
    Tendsto (fun i => ∫⁻ x, gapSq (test a b l (s i) f x) (test a b l (t i) f x) ∂Pstd)
      atTop (𝓝 0) := by
  have hst := product_limit ha hab hl hf hf' hs ht
  have hss := product_limit ha hab hl hf hf' hs hs
  have htt := product_limit ha hab hl hf hf' ht ht
  have hb : limitMoment a b l f ≤ pairTail a b l + farBound a l := by
    apply le_of_tendsto hst
    filter_upwards [Filter.tendsto_atTop.mp hs l,Filter.tendsto_atTop.mp ht l] with i hi hj
    exact product_bound ha b hi hj hf hf'
  have he := ne_of_lt (hb.trans_lt (lt_top_iff_ne_top.mpr
    (ENNReal.add_ne_top.mpr ⟨hl,ENNReal.ofReal_ne_top⟩)))
  have hz := ENNReal.Tendsto.sub (hss.add htt) (hst.add hst)
    (Or.inl (ENNReal.add_ne_top.mpr ⟨he,he⟩))
  rw [tsub_self] at hz
  apply hz.congr'
  filter_upwards [Filter.tendsto_atTop.mp hs l,Filter.tendsto_atTop.mp ht l] with i hi hj
  exact (gap_identity ha b hl hi hj hf hf').symm

end Barrier

end Chart
end DiskDet.Sobolev

