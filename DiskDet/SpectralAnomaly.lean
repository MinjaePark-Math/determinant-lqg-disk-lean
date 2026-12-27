import DiskDet.TransportZeta
import DiskDet.DiskAnomaly

/-! # Reduction of the spectral disk anomaly to small-time heat estimates -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


/-- All smooth metrics have a spectral numerator, and the functional
is the ratio of the two zeta determinants, including their multiplicities. -/
def IsSpectralRatio (d : (ℂ → ℝ) → ℝ) : Prop :=
  ∀ (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f),
    ∃ (N : (system hf).Numerator) (M : (system flat).Numerator),
      (d f : ℂ) = N.determinant / M.determinant

def FlatHeat : Prop := ∃ P : Coeff, (system flat).Expansion P

/-- The averaged weighted heat coefficient required on smooth directions
of zero integrated normal derivative. The two leading powers can vary. -/
def PathHeat : Prop :=
  ∀ (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f),
    ∃ P : Coeff, WeightedExpansion hf P ∧
      (fluxMean f = 0 → P.value = dirichlet f / 12 + boundaryMean f / 6)

theorem spectral_unique {d e : (ℂ → ℝ) → ℝ} (hd : IsSpectralRatio d) (he : IsSpectralRatio e)
    {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : d f = e f := by
  obtain ⟨N,M,h⟩ := hd f hf
  obtain ⟨A,B,k⟩ := he f hf
  apply Complex.ofReal_injective
  rw [h,k,N.determinant_unique A,M.determinant_unique B]

theorem spectral_exists (h0 : FlatHeat) (hw : PathHeat) :
    ∃ d : (ℂ → ℝ) → ℝ, IsSpectralRatio d := by
  classical
  obtain ⟨P,hP⟩ := h0
  let M := System.numerator hP
  have ex (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) :
      ∃ r : ℝ, ∃ N : (system hf).Numerator, (r:ℂ) = N.determinant / M.determinant := by
    obtain ⟨Q,hQ,_⟩ := hw f hf
    let N := transport M hQ
    refine ⟨(N.determinant / M.determinant).re,N,?_⟩
    rw [conformal_ratio M N hQ,Complex.ofReal_re]
  refine ⟨fun f => if h : ContDiff ℝ ∞ f then (ex f h).choose else 1,?_⟩
  intro f hf
  obtain ⟨N,h⟩ := (ex f hf).choose_spec
  refine ⟨N,M,?_⟩
  simpa only [dif_pos hf] using h

theorem spectral_anomaly {d : (ℂ → ℝ) → ℝ} (hd : IsSpectralRatio d) (hw : PathHeat) :
    PolyakovAlvarez d := by
  intro f hf hz
  obtain ⟨N,M,he⟩ := hd f hf
  obtain ⟨P,hp,hv⟩ := hw f hf
  rw [conformal_ratio M N hp,hv hz] at he
  have h : d f = energyDet f := by
    rw [Complex.ofReal_injective he,energyDet]
    congr 1
    ring
  rw [h]
  exact energyDet_formula f hf hz

theorem from_heat (h0 : FlatHeat) (hw : PathHeat) :
    ∃ d : (ℂ → ℝ) → ℝ, IsSpectralRatio d ∧ PolyakovAlvarez d := by
  obtain ⟨d,hd⟩ := spectral_exists h0 hw
  exact ⟨d,hd,spectral_anomaly hd hw⟩

end DiskDet.Sobolev.Spectral

