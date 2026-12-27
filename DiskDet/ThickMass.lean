import DiskDet.ThickGrid
import DiskDet.ThickGaussian

/-! # Negligible mass near low centers in the limiting measure -/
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

namespace Thick

theorem cell_le (k : ℕ) (y : Boundary) :
    arcLaw (cell k y) ≤ ENNReal.ofReal (delta k) := by
  have h : cell k y ⊆ arc y (delta k / 2) := by
    intro z hz
    change dist z y < delta k / 2 at hz
    rw [Subtype.dist_eq,dist_eq_norm] at hz
    exact hz.le
  apply (measure_mono h).trans
  simpa only [show 2 * (delta k / 2) = delta k by ring] using arc_bound y (delta k/2)

theorem finite_miss {a b : ℝ} (ha : 0 < a) (hab : b < a) {k n : ℕ} (hn : k ≤ n)
    (y : Boundary) :
    (∫⁻ x in (high b k y)ᶜ, (approx a n x : Measure Boundary) (cell k y) ∂Pstd) ≤
      miss a b k * ENNReal.ofReal (delta k) := by
  have he (x) : (approx a n x : Measure Boundary) (cell k y) =
      ∫⁻ z in cell k y, ENNReal.ofReal (W a n x z) ∂arcLaw :=
    withDensity_apply _ measurableSet_ball
  simp_rw [he]
  rw [lintegral_lintegral_swap (Wmeas a n).ennreal_ofReal.aemeasurable]
  apply le_trans _ (mul_le_mul_left' (cell_le k y) (miss a b k))
  rw [← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (cell k y) from measurableSet_ball)]
    with z hz
  rw [← lintegral_indicator (high_meas b k y).compl]
  apply miss_bound ha hab hn
  change dist z y < delta k / 2 at hz
  rw [Subtype.dist_eq,dist_eq_norm] at hz
  linarith [delta_pos k]

def missing (C : (ℕ → ℝ) → FiniteMeasure Boundary) (b : ℝ) (k : ℕ) (y : Boundary) :=
  (high b k y)ᶜ.indicator (fun x => (C x : Measure Boundary) (cell k y))

theorem missing_meas {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hm : Measurable (fun x => (C x : Measure Boundary))) (b : ℝ) (k : ℕ) (y : Boundary) :
    Measurable (missing C b k y) :=
  ((Measure.measurable_coe (show MeasurableSet (cell k y) from measurableSet_ball)).comp
    hm).indicator (high_meas b k y).compl

theorem missing_mean {a b : ℝ} (ha : 0 < a) (hab : b < a)
    {C : (ℕ → ℝ) → FiniteMeasure Boundary} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x)))
    (k : ℕ) (y : Boundary) :
    (∫⁻ x, missing C b k y x ∂Pstd) ≤ miss a b k * ENNReal.ofReal (delta k) := by
  let ν := (Pstd).restrict (high b k y)ᶜ
  let f (i : ℕ) (x : ℕ → ℝ) := (approx a (s i) x : Measure Boundary) (cell k y)
  have hf (i) : Measurable (f i) :=
    (Measure.measurable_coe (show MeasurableSet (cell k y) from measurableSet_ball)).comp
      (measurable_radialMeasure arcLaw a (Rpos (s i)) (Rlt (s i)))
  rw [missing,lintegral_indicator (high_meas b k y).compl]
  have hle : (fun x => (C x : Measure Boundary) (cell k y)) ≤ᵐ[ν]
      (fun x => liminf (fun i => f i x) atTop) := by
    filter_upwards [ae_restrict_of_ae hl] with x hx
    exact Frostman.open_lower hx isOpen_ball
  apply (lintegral_mono_ae hle).trans
  apply (lintegral_liminf_le (μ := ν) hf).trans
  have h : (fun i => ∫⁻ x, f i x ∂ν) ≤ᶠ[atTop]
      (fun _ => miss a b k * ENNReal.ofReal (delta k)) :=
    (Filter.tendsto_atTop.mp hs k).mono fun i hi => finite_miss ha hab hi y
  simpa using liminf_le_liminf h

end Thick

end Barrier

end Chart
end DiskDet.Sobolev

