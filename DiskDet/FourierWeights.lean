import DiskDet.FourierRadial
import DiskDet.CircleSupport
import DiskDet.ChartTopology

/-! # The actual finite radial chaos measures

All inputs are the independent Gaussian Fourier coefficients. The
regularized measure exists on every path, with the canonical version
on the conull set of finite weighted mode sums.
-/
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

open UniformEmbedding
open scoped ENNReal

def timeAt (r : ℝ) := -Real.log (1 - r ^ 2)

theorem time_spec {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    0 ≤ timeAt r ∧ 1 - r ^ 2 = Real.exp (-timeAt r) := by
  have h : 0 < 1 - r ^ 2 := by nlinarith
  rw [timeAt,neg_neg,Real.exp_log h]
  exact ⟨neg_nonneg.mpr (Real.log_nonpos h.le (by nlinarith)),rfl⟩

def density (a r : ℝ) (x : ℕ → ℝ) (z : Boundary) :=
  weight a (timeAt r) (fourier r x z)

theorem measurable_density (a : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Measurable (Function.uncurry (density a r)) := by
  have hm := measurable_fourier hr hr'
  change Measurable (fun p => Real.exp (a / 2 * Function.uncurry (fourier r) p -
    a ^ 2 * timeAt r / 4))
  exact ((measurable_const.mul hm).sub measurable_const).exp

theorem continuous_density (a : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) (x : ℕ → ℝ) :
    Continuous (density a r x) :=
  ((continuous_const.mul (continuous_fourier hr hr' x)).sub continuous_const).rexp

theorem mean_density (a : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) (z : Boundary) :
    (∫⁻ x, ENNReal.ofReal (density a r x z) ∂Pstd) = 1 :=
  mean_weight (time_spec hr hr').1 (fourier_gaussian hr hr' (time_spec hr hr').2 z) a

variable (m : Measure Boundary) [IsFiniteMeasure m]

def radialMeasure (a : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) (x : ℕ → ℝ) :
    FiniteMeasure Boundary :=
  ⟨m.withDensity (fun z => ENNReal.ofReal (density a r x z)),by
    apply isFiniteMeasure_withDensity
    have h := (continuous_density a hr hr' x).integrable_of_hasCompactSupport
      (μ := m) (HasCompactSupport.of_compactSpace _)
    exact (lintegral_ofReal_ne_top_iff_integrable h.aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).mpr h⟩

theorem measurable_radialMeasure (a : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Measurable (fun x => (radialMeasure m a hr hr' x : Measure Boundary)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable fun x => (m.withDensity (fun z => ENNReal.ofReal (density a r x z))) s
  simp_rw [withDensity_apply _ hs]
  exact ((measurable_density a hr hr').ennreal_ofReal).lintegral_prod_right'
    (ν := m.restrict s)

theorem expected_measure (a : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {s : Set Boundary} (hs : MeasurableSet s) :
    (∫⁻ x, (radialMeasure m a hr hr' x : Measure Boundary) s ∂Pstd) = m s := by
  change (∫⁻ x, (m.withDensity (fun z => ENNReal.ofReal (density a r x z))) s ∂Pstd) = _
  simp_rw [withDensity_apply _ hs]
  rw [lintegral_lintegral_swap (measurable_density a hr hr').ennreal_ofReal.aemeasurable]
  simp [mean_density a hr hr']

end Chart
end DiskDet.Sobolev

