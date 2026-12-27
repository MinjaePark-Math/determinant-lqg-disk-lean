import DiskDet.EnergyKernel
import DiskDet.CircleTrace

/-! # The reproducing identity immediately after Proposition 2.2 -/
open MeasureTheory Complex Set Metric InnerProductSpace
open scoped RealInnerProductSpace ComplexConjugate ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 750000
noncomputable section
namespace DiskDet.Sobolev.Neumann
open HarmonicMass

open HarmonicKernel

theorem harmonic_evaluation {x : Energy} (hx : WeakHarmonic (observation x)) (a : D) :
    ⟪kernel a,x⟫_ℝ = pointValue a (observation x) := by
  have hh := field_harmonic (weighted_coordinates x)
  rw [pointValue_eq (harmonic_representation hx)
    (fun z hz => (hh z hz).1.continuousAt.continuousWithinAt)]
  exact (evaluation_series a x).unique ((field_locally (weighted_coordinates x)).hasSum a.property)

theorem harmonic_at_zero {x : Energy} (hx : WeakHarmonic (observation x)) :
    pointValue (⟨0,mem_ball_self (by norm_num)⟩ : D) (observation x) = 0 := by
  have hh := field_harmonic (weighted_coordinates x)
  rw [pointValue_eq (harmonic_representation hx)
    (fun z hz => (hh z hz).1.continuousAt.continuousWithinAt)]
  exact field_zero _

theorem observation_represents (u : W12) {f : ℂ → ℝ}
    (hu : (u.val.1 : ℂ → ℝ) =ᵐ[volume] D.indicator f) :
    Represents (observation (gradientClass u)) (fun z => f z - mean u) := by
  rw [observation_weak]
  apply represents_observe
  filter_upwards [hu,Lp.coeFn_sub u.val.1 (constValue (mean u)),
    plane_ae (fun _ => mean u) continuous_const] with z h k e
  change constValue (mean u) z = _ at e
  rw [k,Pi.sub_apply,h,e]
  by_cases hz : z ∈ D <;> simp [hz]

theorem harmonic_shift {f : ℂ → ℝ} (hh : HarmonicOnNhd f D) (c : ℝ) :
    HarmonicOnNhd (fun z => f z - c) D := by
  have hc : HarmonicOnNhd (fun _ : ℂ => -c) D :=
    fun _ _ => ⟨contDiffAt_const, Filter.Eventually.of_forall (fun x => by
      simp [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply])⟩
  simpa only [sub_eq_add_neg] using hh.add hc

theorem harmonic_mean (u : W12) {f : ℂ → ℝ}
    (hu : (u.val.1 : ℂ → ℝ) =ᵐ[volume] D.indicator f)
    (hh : HarmonicOnNhd f D) : mean u = f 0 := by
  have hr := observation_represents u hu
  have hs := harmonic_shift hh (mean u)
  have he := harmonic_at_zero (hr.weakHarmonic hs)
  rw [pointValue_eq hr (fun z hz => (hs z hz).1.continuousAt.continuousWithinAt)] at he
  exact (sub_eq_zero.mp he).symm

/-- For any harmonic representative with square-integrable weak
gradient, the centered value is its Dirichlet pairing with the
energy vector represented by z ↦ -2 log |1-z conj a|. -/
theorem reproducing (a : D) (u : W12) {f : ℂ → ℝ}
    (hu : (u.val.1 : ℂ → ℝ) =ᵐ[volume] D.indicator f)
    (hh : HarmonicOnNhd f D) :
    ⟪kernel a,gradientClass u⟫_ℝ = f a - f 0 := by
  have hr := observation_represents u hu
  have hs := harmonic_shift hh (mean u)
  rw [harmonic_evaluation (hr.weakHarmonic hs),pointValue_eq hr
    (fun z hz => (hs z hz).1.continuousAt.continuousWithinAt), harmonic_mean u hu hh]

end DiskDet.Sobolev.Neumann
