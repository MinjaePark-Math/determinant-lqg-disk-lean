import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic

/-! Gaussian product measures, empirical variances and their separating events. -/

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Topology NNReal

namespace DiskDet.Loops

/-- Empirical second moment of the first n Gaussian coordinates. -/
noncomputable def secondMoment (n : ℕ) (x : ℕ → ℝ) : ℝ := (∑ i ∈ Finset.range n, x i ^ 2) / n

/-- A single empirical variance observation for every boundary coupling. -/
noncomputable def readVariance (x : ℕ → ℝ) : ℝ :=
  open Classical in
  if ∃ a : ℝ, Tendsto (fun n => secondMoment n x) atTop (𝓝 a) then
    limsup (fun n => secondMoment n x) atTop
  else 0

theorem measurable_readVariance : Measurable readVariance := by
  have hm (n : ℕ) : Measurable (secondMoment n) := by unfold secondMoment; fun_prop
  exact Measurable.ite (measurableSet_exists_tendsto hm) (Measurable.limsup hm) measurable_const

/-- The reference law of the independent coefficients. -/
noncomputable def coordinateLaw (v : ℝ≥0) : Measure (ℕ → ℝ) :=
  infinitePi (fun _ : ℕ => gaussianReal 0 v)

private theorem sqMoment (v : ℝ≥0) : (∫ z : ℝ, z^2 ∂gaussianReal 0 v) = v := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  simpa only [integral_id_gaussianReal, sub_zero] using hv

private theorem square_law (v : ℝ≥0) (i : ℕ) :
    IdentDistrib (fun x : ℕ → ℝ => x i ^ 2) (fun z : ℝ => z^2)
      (coordinateLaw v) (gaussianReal 0 v) := by
  have hcoord : IdentDistrib (fun x : ℕ → ℝ => x i) id (coordinateLaw v) (gaussianReal 0 v) := by
    refine ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable, ?_⟩
    rw [Measure.map_id]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 v) i).map_eq
  exact hcoord.comp (u := fun z : ℝ => z^2) (by fun_prop)

/-- The second-moment strong law under the countable Gaussian product,
with the variance calculated from the Gaussian distribution. -/
theorem secondMoment_gaussian_ae (v : ℝ≥0) :
    ∀ᵐ x ∂coordinateLaw v, Tendsto (fun n => secondMoment n x) atTop (𝓝 (v : ℝ)) := by
  let μ := coordinateLaw v
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i x => x i ^ 2
  have hX (i : ℕ) : IdentDistrib (X i) (fun z : ℝ => z^2) μ (gaussianReal 0 v) :=
    square_law v i
  have hi : iIndepFun X μ :=
    iIndepFun_infinitePi (μ := fun _ : ℕ => gaussianReal 0 v)
      (X := fun (_ : ℕ) (z : ℝ) => z ^ 2) (fun i => by fun_prop)
  have hin : Integrable (X 0) μ := (hX 0).integrable_iff.mpr
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  have hll := strong_law_ae_real X hin (fun i j hij => hi.indepFun hij)
    (fun i => (hX i).trans (hX 0).symm)
  rw [(hX 0).integral_eq, sqMoment] at hll
  exact hll

theorem readVariance_gaussian_ae (v : ℝ≥0) :
    ∀ᵐ x ∂coordinateLaw v, readVariance x = (v : ℝ) := by
  filter_upwards [secondMoment_gaussian_ae v] with x hx
  simp [readVariance, show ∃ a : ℝ, Tendsto (fun n => secondMoment n x) atTop (𝓝 a) from ⟨_, hx⟩,
    hx.limsup_eq]

/-- Two distinct variances give singular laws on the infinite observation. -/
theorem coordinateLaw_mutuallySingular {v w : ℝ≥0} (h : v ≠ w) :
    (coordinateLaw v).MutuallySingular (coordinateLaw w) := by
  let s := {x | readVariance x = (w : ℝ)}
  refine ⟨s, measurableSet_eq_fun measurable_readVariance measurable_const, ?_, ?_⟩
  · suffices hf : ∀ᵐ x ∂coordinateLaw v, readVariance x ≠ (w : ℝ) by
      simpa only [not_not, s] using ae_iff.mp hf
    filter_upwards [readVariance_gaussian_ae v] with x hx
    intro heq
    exact h (NNReal.coe_injective (by linarith))
  · exact ae_iff.mp (readVariance_gaussian_ae w)

instance (v : ℝ≥0) : IsProbabilityMeasure (coordinateLaw v) := by
  unfold coordinateLaw
  infer_instance

end DiskDet.Loops
