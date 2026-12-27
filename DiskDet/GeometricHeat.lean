import DiskDet.GeometricPowers
import DiskDet.GeometricCoefficient
import DiskDet.SpectralDisk

/-! # Local heat coefficients sufficient for the disk spectral theorem -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


def geometricCoeff (f : ℂ → ℝ) (a : ℝ) : Coeff :=
  ⟨areaTerm f a,rimTerm f a,curvatureTerm f a⟩

theorem geometric_integrable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    IntegrableCoeff (geometricCoeff f) := by
  refine ⟨area_int hf.continuous,rim_int hf.continuous,?_⟩
  have hc : Continuous (curvatureTerm f) := by
    rw [show curvatureTerm f = fun a => a * (dirichlet f / 6) +
      boundaryMean f / 6 + fluxMean f / 4 from funext (curvature_formula hf)]
    fun_prop
  exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem model_powers (P : Coeff) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    P.model t = (↑(P.area/t + P.rim/Real.sqrt t + P.value) : ℂ) := by
  rw [P.model_real ht.1]
  apply congrArg Complex.ofReal
  simp only [Coeff.realModel,indicator_of_mem ht,Real.rpow_neg_one,
    Real.rpow_neg ht.1.le,Real.rpow_zero,mul_one,Real.sqrt_eq_rpow,div_eq_mul_inv]

/-- The remaining analytic estimate, expressed directly using the actual
eigenfunction trace and the candidate geometric coefficients. -/
def LocalHeatEstimate : Prop :=
  ∀ (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f), ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0,
    ∀ a ∈ Icc (0:ℝ) 1, ‖insertedHeat hf a t -
      (↑(areaTerm f a / t + rimTerm f a / Real.sqrt t + curvatureTerm f a) : ℂ)‖ ≤
        K * Real.sqrt t

theorem LocalHeatEstimate.smooth (h : LocalHeatEstimate) : SmoothHeat := by
  intro f hf
  obtain ⟨K,hK⟩ := h f hf
  refine ⟨geometricCoeff f,geometric_integrable hf,⟨K,?_⟩,?_⟩
  · filter_upwards [hK,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht' ht''
    intro a ha
    rw [model_powers _ (show t ∈ Ioc (0:ℝ) 1 from ⟨ht',le_of_lt ht''⟩),
      ← Real.sqrt_eq_rpow,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact ht a ha
  · intro hz a _
    change curvatureTerm f a = _
    rw [curvature_formula hf,hz,zero_div,add_zero]

theorem LocalHeatEstimate.disk (h : LocalHeatEstimate) (B : SmoothBasis) :
    ∃ det : (ℂ → ℝ) → ℝ, IsSpectralRatio det ∧
      ∀ p q b d : ℝ, 0 < p → 0 < q → 0 < b → 0 < d →
        Conclusions B q d
          (fun n m => (diskLaw B p b).withDensity (diskWeight B det p q b d n m))
          (fun n m => cutoffCentered B n m p q b d) :=
  h.smooth.disk B

end DiskDet.Sobolev.Spectral

