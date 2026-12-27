import DiskDet.IntegratedGeometry
import DiskDet.TraceDerivative
import DiskDet.FlatFromPath

/-! # A relative heat cutoff criterion for the spectral disk theorem -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

open scoped Real

variable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)

/-- Geometric terms for the difference of the integrated heat traces.
The boundary derivative uses the outward normal on the unit circle. -/
def cutoffTerms (f : ℂ → ℝ) (t : ℝ) : ℝ :=
  areaChange f / (4*π*t) - rimChange f / (4*Real.sqrt π*Real.sqrt t) +
    dirichlet f / 6 + boundaryMean f / 3 + fluxMean f / 2

def cutoffError (hf : ContDiff ℝ ∞ f) (t : ℝ) : ℂ :=
  (system hf).heatTail t - (system flat).heatTail t - (cutoffTerms f t : ℂ)

theorem cutoff_error_eq {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    cutoffError hf t = 2 * weightedRemainder hf (averageCoeff (geometricCoeff f)) t := by
  rw [cutoffError,cutoff_variation hf ht.1,weightedRemainder,model_powers _ ht,
    integrated_area hf,integrated_rim hf,integrated_constant hf,cutoffTerms]
  push_cast
  ring

theorem cutoff_error_iff :
    cutoffError hf =O[𝓝[>] 0] (fun t : ℝ => t ^ (1/2:ℝ)) ↔
      WeightedExpansion hf (averageCoeff (geometricCoeff f)) := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      cutoffError hf t = 2 * weightedRemainder hf (averageCoeff (geometricCoeff f)) t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
    exact cutoff_error_eq hf ⟨ht,le_of_lt ht'⟩
  constructor
  · intro h
    refine (h.const_mul_left (2:ℂ)⁻¹).congr' ?_ EventuallyEq.rfl
    filter_upwards [he] with t ht
    rw [ht,inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]
  · intro h
    exact (IsBigO.const_mul_left h (2:ℂ)).congr' (he.mono fun _ h' => h'.symm)
      EventuallyEq.rfl

/-- A sufficient spectral estimate involving only the two endpoint metrics.
It is independent of any choice of eigenvectors for the intermediate metrics. -/
def RelativeHeatEstimate : Prop :=
  ∀ (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f),
    cutoffError hf =O[𝓝[>] 0] (fun t : ℝ => t ^ (1/2:ℝ))

theorem RelativeHeatEstimate.path (h : RelativeHeatEstimate) : PathHeat := by
  intro f hf
  refine ⟨averageCoeff (geometricCoeff f),(cutoff_error_iff hf).mp (h f hf),?_⟩
  intro hz
  rw [integrated_constant hf,hz,zero_div,add_zero]

theorem LocalHeatEstimate.relative (h : LocalHeatEstimate) : RelativeHeatEstimate := by
  intro f hf
  apply (cutoff_error_iff hf).mpr
  apply average_expansion (geometric_integrable hf)
  obtain ⟨K,hK⟩ := h f hf
  refine ⟨K,?_⟩
  filter_upwards [hK,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht' ht''
  intro a ha
  rw [model_powers _ (show t ∈ Ioc (0:ℝ) 1 from ⟨ht',le_of_lt ht''⟩),
    ← Real.sqrt_eq_rpow,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact ht a ha

end DiskDet.Sobolev.Spectral

