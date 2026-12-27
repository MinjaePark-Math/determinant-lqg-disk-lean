import DiskDet.BarrierCauchy

/-! # Removing the barrier in mean for tests between zero and one -/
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
def raw (a : ℝ) (n : ℕ) (f : Boundary → ℝ≥0∞) (x : ℕ → ℝ) :=
  ∫⁻ z, f z ∂(approx a n x : Measure Boundary)

theorem raw_meas (a : ℝ) (n : ℕ) (hf : Measurable f) : Measurable (raw a n f) :=
  (Measure.measurable_lintegral hf).comp
    (measurable_radialMeasure arcLaw a (Rpos n) (Rlt n))

theorem raw_repr (a : ℝ) (n : ℕ) (hf : Measurable f) (x : ℕ → ℝ) :
    raw a n f x = ∫⁻ z, ENNReal.ofReal (W a n x z) * f z ∂arcLaw :=
  lintegral_withDensity_eq_lintegral_mul _
    (continuous_density a (Rpos n) (Rlt n) x).measurable.ennreal_ofReal hf

theorem raw_finite (a : ℝ) (n : ℕ) (hf' : ∀ z, f z ≤ 1) (x : ℕ → ℝ) :
    raw a n f x ≠ ⊤ := by
  have h := lintegral_mono (μ := (approx a n x : Measure Boundary)) (g := fun _ => 1) hf'
  rw [lintegral_const,one_mul] at h
  exact ne_of_lt (h.trans_lt (measure_lt_top _ _))

theorem test_raw (a b : ℝ) (l n : ℕ) (hf : Measurable f) (x : ℕ → ℝ) :
    test a b l n f x ≤ raw a n f x := by
  rw [raw_repr a n hf]
  exact lintegral_mono fun z => mul_le_mul_of_nonneg_right (G_le a b l n x z) (zero_le _)

def reading (a : ℝ) (n : ℕ) (f : Boundary → ℝ≥0∞) (x : ℕ → ℝ) := (raw a n f x).toReal
def retained (a b : ℝ) (l n : ℕ) (f : Boundary → ℝ≥0∞) (x : ℕ → ℝ) :=
  (test a b l n f x).toReal

theorem close_test (a b : ℝ) (l n : ℕ) (hf : Measurable f) (hf' : ∀ z, f z ≤ 1)
    (x : ℕ → ℝ) :
    edist (reading a n f x) (retained a b l n f x) ≤ massAt a n x - total a b l n x := by
  have h := test_raw a b l n hf x
  have hr := raw_finite a n hf' x
  have ht := test_finite a b l n hf' x
  have hT := ne_of_lt ((total_le a b l n x).trans_lt
    (measure_lt_top (approx a n x : Measure Boundary) _))
  rw [reading,retained,edist_dist,Real.dist_eq,abs_of_nonneg
    (sub_nonneg.mpr ((ENNReal.toReal_le_toReal ht hr).mpr h)),
    ← ENNReal.toReal_sub_of_le h hr,ENNReal.ofReal_toReal
      (ne_of_lt (lt_of_le_of_lt tsub_le_self (lt_top_iff_ne_top.mpr hr)))]
  have hg : Measurable (G a b l n x) := by
    change Measurable (Function.uncurry (G a b l n) ∘ (fun z => (x,z)))
    exact (Gmeas a b l n).comp (measurable_const.prodMk measurable_id)
  have he : massAt a n x = ∫⁻ z, ENNReal.ofReal (W a n x z) ∂arcLaw := by
    change (arcLaw.withDensity (fun z => ENNReal.ofReal (W a n x z))) univ = _
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rw [raw_repr _ _ hf,he]
  unfold total test
  rw [← lintegral_sub (hg.mul hf) ht (ae_of_all _ fun z =>
    mul_le_mul_of_nonneg_right (G_le a b l n x z) (zero_le _)),
    ← lintegral_sub hg hT (ae_of_all _ (G_le a b l n x))]
  apply lintegral_mono
  intro z
  dsimp only
  unfold G
  split
  · simp
  · simpa using (show ENNReal.ofReal (W a n x z) * f z ≤ ENNReal.ofReal (W a n x z)
      from mul_le_of_le_one_right' (hf' z))

theorem close_expected {a b : ℝ} (ha : 0 < a) (hab : a < b) (l n : ℕ)
    (hf : Measurable f) (hf' : ∀ z, f z ≤ 1) :
    (∫⁻ x, edist (reading a n f x) (retained a b l n f x) ∂Pstd) ≤ lossTail a b l := by
  have ht := lintegral_mono (μ := Pstd) (total_le a b l n)
  rw [mean_massAt] at ht
  apply le_trans (lintegral_mono (μ := Pstd) (close_test a b l n hf hf'))
  rw [lintegral_sub (total_meas _ _ _ _) (ne_of_lt (ht.trans_lt ENNReal.one_lt_top))
    (ae_of_all _ (total_le a b l n)),mean_massAt,tsub_le_iff_right,add_comm]
  exact total_mean ha hab l n

end Barrier

end Chart
end DiskDet.Sobolev

