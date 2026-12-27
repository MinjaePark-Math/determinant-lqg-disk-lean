import DiskDet.SemicirclePinSeries
import DiskDet.SobolevInjection

/-! # Basis-independent correction for pinning on the unit semicircle
The correction is deterministic. The Dirichlet part is the Riesz
representative of the trace average, and the harmonic part is given by
the averages of the disk modes. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped InnerProductSpace NNReal
noncomputable section
namespace DiskDet.Semicircle
open HarmonicMass Sobolev
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw;infer_instance

open scoped ENNReal
open HarmonicKernel
variable (B : SmoothBasis) (x : ℝ) {r : ℝ}

def pinHarmonic (x r : ℝ) := ∑' j, avg x r (mode j ∘ chart) • harmonicImage j

theorem pinHarmonic_sum (hr : 0 < r) :
    HasSum (fun j => avg x r (mode j ∘ chart) • harmonicImage j) (pinHarmonic x r) := by
  apply Summable.hasSum
  have hs : Summable (fun j => ‖avg x r (mode j ∘ chart)‖^2) := by
    simp_rw [← coord_mean x hr]
    exact GaussianSeries.coord_orthonormal.inner_products_summable _
  apply Summable.of_norm_bounded (hs.add harmonic_summable)
  intro i
  rw [norm_smul]
  nlinarith [sq_nonneg (‖avg x r (mode i ∘ chart)‖ - ‖harmonicImage i‖),
    sq_nonneg ‖avg x r (mode i ∘ chart)‖,sq_nonneg ‖harmonicImage i‖]

theorem pinHarmonic_weak (hr : 0 < r) : WeakHarmonic (pinHarmonic x r) := by
  apply isClosed_weakHarmonic.mem_of_tendsto (pinHarmonic_sum x hr)
  apply Eventually.of_forall
  intro s t
  simp only [map_sum,map_smul,fun i => weakHarmonic_mode i t,smul_zero,Finset.sum_const_zero]

theorem rebase_eq (hr : 0 < r) :
    rebase B x r = Chart.embedding (traceVector x hr) + pinHarmonic x r := by
  rw [rebase,bulk_covector_eq B x hr]
  congr 1
  apply ext_inner_left ℝ
  intro t
  apply (harmonic_covector_series x hr (innerSL ℝ t)).unique
  simpa only [map_smul,smul_eq_mul] using (pinHarmonic_sum x hr).mapL (innerSL ℝ t)

theorem arc_congr_open {f g : ℂ → ℝ}
    (h : ∀ θ ∈ Ioo (0:ℝ) Real.pi, f (circleMap x r θ) = g (circleMap x r θ)) :
    avg x r f = avg x r g := by
  rw [avg,avg,intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact congrArg (_ * ·) (setIntegral_congr_fun measurableSet_Ioo h)

theorem harmonic_mean_square (hr : 0 < r) :
    ‖meanVector x r‖^2 = avg x r (fun z =>
      avg x r (fun w => K (chart z) (chart w))) := by
  rw [← real_inner_self_eq_norm_sq,← test_avg _ x hr]
  apply arc_congr_open
  intro θ hθ
  rw [test,real_inner_comm,← test_avg _ x hr]
  apply arc_congr_open
  intro φ hφ
  exact pointL2_inner (chart_lt (arch_pos x hr hθ)) (chart_lt (arch_pos x hr hφ))

def unitCorrection := Chart.embedding (traceVector 0 one_pos) + pinHarmonic 0 1

def unitShift := -(‖traceVector 0 one_pos‖^2 +
    avg 0 1 (fun z => avg 0 1 (fun w => K (chart z) (chart w)))) / 2

theorem unitCorrection_coefficient (t : Test) :
    coefficient t (unitCorrection + unitShift • oneImage) = traceValue 0 1 t := by
  have hh := (weakHarmonic_iff _).mp (pinHarmonic_weak 0 one_pos) t
  have hc := (weakHarmonic_iff _).mp weakHarmonic_one t
  rw [unitCorrection,map_add,map_add,map_smul,hh,hc,smul_zero,add_zero,add_zero]
  exact (coefficient_energy t _).trans ((trace_inner 0 one_pos _).trans (trace_apply 0 one_pos t))

/-- The corrected unit-semicircle pin gives the disk measure with
Jacobian q. Identifying the explicit correction above with the logarithmic
Cayley offset is still required for the half-plane formula. -/
theorem unit_pin_change {q : ℝ} (hq : 0 < q) :
    (freeSource.prod (FullField.constantMeasure q)).map (fun z : FreeSample × ℝ =>
      q⁻¹ • (diskSample B z.1 + (-fullMean B 0 1 z.1) • oneImage + z.2 • oneImage) +
        (unitCorrection + unitShift • oneImage)) =
      ENNReal.ofReal q • diskLaw B q q := by
  have h := pin_change B 0 hq one_pos
  rw [rebase_eq B 0 one_pos,fullVariance,harmonic_mean_square 0 one_pos] at h
  exact h


end DiskDet.Semicircle
end
