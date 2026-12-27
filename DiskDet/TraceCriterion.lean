import DiskDet.HeatFinitePart

/-! # Identifying the only undetermined constant from the cutoff limit -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

variable {f : ℂ → ℝ} {hf : ContDiff ℝ ∞ f}

def adjustedCoeff (f : ℂ → ℝ) (c : ℝ) : Coeff :=
  let P := averageCoeff (geometricCoeff f)
  {P with value := P.value + c/2}

theorem adjusted_error {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (c : ℝ) :
    (2:ℂ)⁻¹ * (cutoffError hf t - c) = weightedRemainder hf (adjustedCoeff f c) t := by
  rw [cutoff_error_eq hf ht,weightedRemainder,weightedRemainder,
    model_powers _ ht,model_powers _ ht]
  simp only [adjustedCoeff]
  push_cast
  ring

theorem TraceRate.expansion (h : TraceRate hf) :
    ∃ c : ℝ, Tendsto (cutoffError hf) (𝓝[>] 0) (𝓝 (c:ℂ)) ∧
      WeightedExpansion hf (adjustedCoeff f c) := by
  obtain ⟨c,hl,he⟩ := cutoff_rate hf h
  refine ⟨c,hl,(he.const_mul_left (2:ℂ)⁻¹).congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
  exact adjusted_error ⟨ht,le_of_lt ht'⟩ c

def OrdinaryTraceEstimate : Prop :=
  ∀ (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f), TraceRate hf

def ZeroFluxLimit : Prop :=
  ∀ (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f), fluxMean f = 0 →
    Tendsto (cutoffError hf) (𝓝[>] 0) (𝓝 0)

theorem OrdinaryTraceEstimate.path (h : OrdinaryTraceEstimate) (h₀ : ZeroFluxLimit) :
    PathHeat := by
  intro f hf
  obtain ⟨c,hl,he⟩ := (h f hf).expansion
  refine ⟨adjustedCoeff f c,he,fun hz => ?_⟩
  have hc := Complex.ofReal_eq_zero.mp (tendsto_nhds_unique hl (h₀ f hf hz))
  simp only [adjustedCoeff,integrated_constant hf,hz,hc,zero_div,add_zero]

end DiskDet.Sobolev.Spectral

