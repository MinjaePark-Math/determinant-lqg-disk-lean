import DiskDet.RealTruncation

/-! # The barrier removes uniformly little mass at arbitrary radii -/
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

theorem loss_meas (a b : ℝ) (n : Radius) (k : ℕ) (z : Boundary) :
    Measurable (fun x => loss a b n k x z) := by
  have hx (i) : Measurable (fun x => X i x z) :=
    slice (Xmeas i) z
  have hv : Measurable (fun x => value n x z) := slice (value_meas n) z
  unfold loss
  fun_prop

theorem G_mean {a b : ℝ} (ha : 0 < a) (hab : a < b) (l : ℕ) (n : Radius) (z : Boundary) :
    1 ≤ (∫⁻ x, G a b l n x z ∂Pstd) + lossTail a b l := by
  rw [← weight_mean a n z]
  apply le_trans (lintegral_mono (μ := Pstd) (fun x => G_loss hab l n x z))
  have hm : Measurable (fun x => G a b l n x z) :=
    slice (Gmeas a b l n) z
  rw [lintegral_add_left hm,lintegral_tsum (fun j => (loss_meas a b n (j+l) z).aemeasurable)]
  exact add_le_add le_rfl (ENNReal.tsum_le_tsum fun j => loss_integral ha hab n (j+l) z)


def total (a b : ℝ) (l : ℕ) (n : Radius) (x : ℕ → ℝ) := ∫⁻ z, G a b l n x z ∂arcLaw
theorem total_meas (a b : ℝ) (l : ℕ) (n : Radius) : Measurable (total a b l n) :=
  (Gmeas a b l n).lintegral_prod_right


def massAt (a : ℝ) (n : Radius) (x : ℕ → ℝ) := (law a n x : Measure Boundary) univ

theorem meas_massAt (a : ℝ) (n : Radius) : Measurable (massAt a n) :=
  (Measure.measurable_coe MeasurableSet.univ).comp
    (measurable_radialMeasure arcLaw a n.property.1 n.property.2)

theorem mean_massAt (a : ℝ) (n : Radius) : (∫⁻ x, massAt a n x ∂Pstd) = 1 :=
  (expected_measure arcLaw a n.property.1 n.property.2 MeasurableSet.univ).trans measure_univ

theorem total_le (a b : ℝ) (l : ℕ) (n : Radius) (x : ℕ → ℝ) : total a b l n x ≤ massAt a n x := by
  change total a b l n x ≤ (arcLaw.withDensity (fun z => ENNReal.ofReal (weightAt a n x z))) univ
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact lintegral_mono (G_le a b l n x)


theorem total_mean {a b : ℝ} (ha : 0 < a) (hab : a < b) (l : ℕ) (n : Radius) :
    1 ≤ (∫⁻ x, total a b l n x ∂Pstd) + lossTail a b l := by
  unfold total
  rw [lintegral_lintegral_swap (Gmeas a b l n).aemeasurable]
  have hm := (Gmeas a b l n).lintegral_prod_left (μ := Pstd)
  have h := lintegral_mono (μ := arcLaw) (f := fun _ => 1)
    (g := fun z => (∫⁻ x, G a b l n x z ∂Pstd) + lossTail a b l) (G_mean ha hab l n)
  rw [lintegral_add_right _ measurable_const] at h
  simpa using h


variable {f : Boundary → ℝ≥0∞}
def test (a b : ℝ) (l : ℕ) (n : Radius) (f : Boundary → ℝ≥0∞) (x : ℕ → ℝ) :=
  ∫⁻ z, G a b l n x z * f z ∂arcLaw

theorem test_meas (a b : ℝ) (l : ℕ) (n : Radius) (hf : Measurable f) :
    Measurable (test a b l n f) :=
  ((Gmeas a b l n).mul (hf.comp measurable_snd)).lintegral_prod_right

theorem test_bound (a b : ℝ) (l : ℕ) (n : Radius) (hf' : ∀ z, f z ≤ 1) (x : ℕ → ℝ) :
    test a b l n f x ≤ massAt a n x :=
  (lintegral_mono (μ := arcLaw) (fun z =>
    (show G a b l n x z * f z ≤ G a b l n x z from mul_le_of_le_one_right' (hf' z)))).trans
      (total_le a b l n x)

theorem test_finite (a b : ℝ) (l : ℕ) (n : Radius) (hf' : ∀ z, f z ≤ 1) (x : ℕ → ℝ) :
    test a b l n f x ≠ ⊤ :=
  ne_of_lt ((test_bound a b l n hf' x).trans_lt (measure_lt_top (law a n x : Measure Boundary) _))


def raw (a : ℝ) (n : Radius) (f : Boundary → ℝ≥0∞) (x : ℕ → ℝ) :=
  ∫⁻ z, f z ∂(law a n x : Measure Boundary)

theorem raw_meas (a : ℝ) (n : Radius) (hf : Measurable f) : Measurable (raw a n f) :=
  (Measure.measurable_lintegral hf).comp
    (measurable_radialMeasure arcLaw a n.property.1 n.property.2)

theorem raw_repr (a : ℝ) (n : Radius) (hf : Measurable f) (x : ℕ → ℝ) :
    raw a n f x = ∫⁻ z, ENNReal.ofReal (weightAt a n x z) * f z ∂arcLaw :=
  lintegral_withDensity_eq_lintegral_mul _
    (continuous_density a n.property.1 n.property.2 x).measurable.ennreal_ofReal hf

theorem raw_finite (a : ℝ) (n : Radius) (hf' : ∀ z, f z ≤ 1) (x : ℕ → ℝ) :
    raw a n f x ≠ ⊤ := by
  have h := lintegral_mono (μ := (law a n x : Measure Boundary)) (g := fun _ => 1) hf'
  rw [lintegral_const,one_mul] at h
  exact ne_of_lt (h.trans_lt (measure_lt_top _ _))

theorem test_raw (a b : ℝ) (l : ℕ) (n : Radius) (hf : Measurable f) (x : ℕ → ℝ) :
    test a b l n f x ≤ raw a n f x := by
  rw [raw_repr a n hf]
  exact lintegral_mono fun z => mul_le_mul_of_nonneg_right (G_le a b l n x z) (zero_le _)

def reading (a : ℝ) (n : Radius) (f : Boundary → ℝ≥0∞) (x : ℕ → ℝ) := (raw a n f x).toReal
def retained (a b : ℝ) (l : ℕ) (n : Radius) (f : Boundary → ℝ≥0∞) (x : ℕ → ℝ) :=
  (test a b l n f x).toReal

theorem close_test (a b : ℝ) (l : ℕ) (n : Radius) (hf : Measurable f) (hf' : ∀ z, f z ≤ 1)
    (x : ℕ → ℝ) :
    edist (reading a n f x) (retained a b l n f x) ≤ massAt a n x - total a b l n x := by
  have h := test_raw a b l n hf x
  have hr := raw_finite a n hf' x
  have ht := test_finite a b l n hf' x
  have hT := ne_of_lt ((total_le a b l n x).trans_lt
    (measure_lt_top (law a n x : Measure Boundary) _))
  rw [reading,retained,edist_dist,Real.dist_eq,abs_of_nonneg
    (sub_nonneg.mpr ((ENNReal.toReal_le_toReal ht hr).mpr h)),
    ← ENNReal.toReal_sub_of_le h hr,ENNReal.ofReal_toReal
      (ne_of_lt (lt_of_le_of_lt tsub_le_self (lt_top_iff_ne_top.mpr hr)))]
  have hg : Measurable (G a b l n x) := by
    change Measurable (Function.uncurry (G a b l n) ∘ (fun z => (x,z)))
    exact (Gmeas a b l n).comp (measurable_const.prodMk measurable_id)
  have he : massAt a n x = ∫⁻ z, ENNReal.ofReal (weightAt a n x z) ∂arcLaw := by
    change (arcLaw.withDensity (fun z => ENNReal.ofReal (weightAt a n x z))) univ = _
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
  · simpa using (show ENNReal.ofReal (weightAt a n x z) * f z ≤ ENNReal.ofReal (weightAt a n x z)
      from mul_le_of_le_one_right' (hf' z))

theorem close_expected {a b : ℝ} (ha : 0 < a) (hab : a < b) (l : ℕ) (n : Radius)
    (hf : Measurable f) (hf' : ∀ z, f z ≤ 1) :
    (∫⁻ x, edist (reading a n f x) (retained a b l n f x) ∂Pstd) ≤ lossTail a b l := by
  have ht := lintegral_mono (μ := Pstd) (total_le a b l n)
  rw [mean_massAt] at ht
  apply le_trans (lintegral_mono (μ := Pstd) (close_test a b l n hf hf'))
  rw [lintegral_sub (total_meas _ _ _ _) (ne_of_lt (ht.trans_lt ENNReal.one_lt_top))
    (ae_of_all _ (total_le a b l n)),mean_massAt,tsub_le_iff_right,add_comm]
  exact total_mean ha hab l n



end Arbitrary

end Barrier

end Chart
end DiskDet.Sobolev

