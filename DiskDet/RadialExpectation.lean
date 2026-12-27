import DiskDet.RadialInProbability

/-! # The intensity of the limiting circle chaos is normalized arc length -/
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

theorem expected_raw (a : ℝ) (n : ℕ) (f : BTest) :
    (∫⁻ x, raw a n (asTest f) x ∂Pstd) = ∫⁻ z, (f z : ℝ≥0∞) ∂arcLaw := by
  have hm : Measurable (fun p : (ℕ → ℝ) × Boundary =>
      ENNReal.ofReal (W a n p.1 p.2) * asTest f p.2) :=
    (Wmeas _ _).ennreal_ofReal.mul ((asTest_meas f).comp measurable_snd)
  simp_rw [raw_repr a n (asTest_meas f)]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  rw [lintegral_mul_const' _ _ (show asTest f z ≠ ⊤ from ENNReal.coe_ne_top),Wmean,one_mul]
  rfl

theorem intensity {a : ℝ} (ha : 0 < a) (ha' : a < 2)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x))) :
    (Pstd).bind (fun x => (C x : Measure Boundary)) = arcLaw := by
  let μ := (Pstd).bind (fun x => (C x : Measure Boundary))
  have hμ : μ univ = 1 := by
    unfold μ
    rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
    exact weak_limit_mass ha ha' hs hl
  letI : IsProbabilityMeasure μ := ⟨hμ⟩
  have h (f : BTest) : (∫⁻ z, (f z : ℝ≥0∞) ∂μ) ≤ ∫⁻ z, (f z : ℝ≥0∞) ∂arcLaw := by
    have hf := lintegral_liminf_le (μ := Pstd) (fun i => raw_meas a (s i) (asTest_meas f))
    simp only [expected_raw,liminf_const] at hf
    unfold μ
    rw [Measure.lintegral_bind hm.aemeasurable f.continuous.measurable.coe_nnreal_ennreal.aemeasurable]
    apply le_trans _ hf
    apply lintegral_mono_ae
    filter_upwards [hl] with x hx
    exact (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hx f).liminf_eq.ge
  change μ = arcLaw
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  apply le_antisymm (h f)
  obtain ⟨c,g,hg,he⟩ := normalize_test f
  let F : BTest := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => c - f z,continuous_const.sub f.continuous⟩
  have hsum (ν : Measure Boundary) [IsProbabilityMeasure ν] :
      (∫⁻ z, (f z : ℝ≥0∞) ∂ν) + (∫⁻ z, (F z : ℝ≥0∞) ∂ν) = c := by
    rw [← lintegral_add_left f.continuous.measurable.coe_nnreal_ennreal]
    have hc (z) : (f z : ℝ≥0∞) + F z = c := by
      rw [← ENNReal.coe_add,ENNReal.coe_inj]
      change f z + (c - f z) = c
      apply add_tsub_cancel_of_le
      rw [he]
      exact mul_le_of_le_one_right' (hg z)
    simp_rw [hc]
    simp
  have hc := (hsum arcLaw).trans (hsum μ).symm
  have hfin : (∫⁻ z, (F z : ℝ≥0∞) ∂μ) ≠ ⊤ :=
    ne_of_lt ((le_add_self).trans_lt ((hsum μ).trans_lt ENNReal.coe_lt_top))
  exact (ENNReal.le_of_add_le_add_right hfin
    ((add_le_add le_rfl (h F)).trans hc.le))

end Barrier

end Chart
end DiskDet.Sobolev

