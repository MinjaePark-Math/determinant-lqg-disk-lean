import DiskDet.HeatCoefficient
import DiskDet.SpectralAnomaly

/-! # From the uniform weighted heat expansion to the integrated estimate -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


variable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (P : ℝ → Coeff)

def UniformExpansion : Prop :=
  ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ Icc (0:ℝ) 1,
    ‖insertedHeat hf a t - (P a).model t‖ ≤ K * ‖t ^ (1/2 : ℝ)‖

theorem inserted_integrable {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun a => insertedHeat hf a t) (Ioc 0 1) := by
  obtain ⟨C,d,_,_,h⟩ := uniform_inserted hf
  apply (integrable_const (μ := volume.restrict (Ioc (0:ℝ) 1))
    (C / t^2 * Real.exp (-d*t))).mono' (trace_measurable hf t ht).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  exact h a ⟨ha.1.le,ha.2⟩ t ht

variable {hf P}

theorem average_expansion (hi : IntegrableCoeff P) (hu : UniformExpansion hf P) :
    WeightedExpansion hf (averageCoeff P) := by
  obtain ⟨K,hK⟩ := hu
  refine isBigO_iff.mpr ⟨K,?_⟩
  filter_upwards [hK,self_mem_nhdsWithin] with t h ht
  rw [weightedRemainder,averagedHeat,← model_average hi,
    ← integral_sub (inserted_integrable hf ht) (model_integrable hi t)]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun a => insertedHeat hf a t - (P a).model t) (s := Ioc (0:ℝ) 1) (by simp)
    (fun a ha => h a ⟨ha.1.le,ha.2⟩)
  rwa [Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,mul_one] at hb

/-- A heat-trace statement for a smooth conformal direction. The constant
term here is needed only on directions of zero total normal derivative. -/
def SmoothHeat : Prop :=
  ∀ (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f), ∃ P : ℝ → Coeff,
    IntegrableCoeff P ∧ UniformExpansion hf P ∧
      (fluxMean f = 0 → ∀ a ∈ Icc (0:ℝ) 1,
        (P a).value = a * (dirichlet f / 6) + boundaryMean f / 6)

theorem SmoothHeat.path (h : SmoothHeat) : PathHeat := by
  intro f hf
  obtain ⟨P,hi,hu,hv⟩ := h f hf
  refine ⟨averageCoeff P,average_expansion hi hu,fun hz => ?_⟩
  have he : (averageCoeff P).value =
      ∫ a in (0:ℝ)..1, a * (dirichlet f / 6) + boundaryMean f / 6 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc (fun a ha => hv hz a ⟨ha.1.le,ha.2⟩)
  rw [he,intervalIntegral.integral_add
    ((show Continuous (fun a : ℝ => a * (dirichlet f / 6)) by fun_prop).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_mul_const,integral_id,intervalIntegral.integral_const,smul_eq_mul]
  ring

end DiskDet.Sobolev.Spectral

