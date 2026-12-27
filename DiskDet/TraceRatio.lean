import DiskDet.TraceCriterion

/-! # Spectral existence separated from evaluation of the finite part -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

theorem OrdinaryTraceEstimate.flat_numerator (hw : OrdinaryTraceEstimate) : Nonempty (system flat).Numerator := by
  have hex (c : ℝ) : ∃ P, WeightedExpansion (shifted flat c) P := by
    obtain ⟨v,_,hv⟩ := (hw _ (shifted flat c)).expansion
    exact ⟨_,hv⟩
  choose P hP using hex
  let F (c : ℝ) := insertNumerator (shifted flat c) (P c)
  let G (s : ℂ) := poles s * zeta flat s
  obtain ⟨H,hh,he,_⟩ := gluing_divisors F G (fun c => insert_regular (hP c))
    (fun c _ hp => constant_variation (hP c) hp)
  have hu : {z : ℂ | 1 < z.re} ⊆ strip := by
    intro z hz
    change 1 < z.re at hz
    change -(1/2) < z.re
    linarith
  have hg : AnalyticOnNhd ℂ G {z | 1 < z.re} :=
    fun z hz => (poles_analytic z).mul ((system flat).analytic z hz)
  refine ⟨⟨H,hh,fun s hs => ?_⟩⟩
  exact half_plane_identity (hh.mono hu) hg he (show s ∈ {z : ℂ | 1 < z.re} from hs)

/-- The estimate for ordinary heat traces alone suffices for existence
of the spectral ratio, with the finite part displayed explicitly. -/
theorem OrdinaryTraceEstimate.spectral (hw : OrdinaryTraceEstimate) :
    ∃ d : (ℂ → ℝ) → ℝ, IsSpectralRatio d ∧
      ∀ (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f), ∃ c : ℝ,
        Tendsto (cutoffError hf) (𝓝[>] 0) (𝓝 (c:ℂ)) ∧
        d f = Real.exp (-dirichlet f / 6 - boundaryMean f / 3 - fluxMean f / 2 - c) := by
  classical
  obtain ⟨M⟩ := hw.flat_numerator
  choose C hC hW using fun f hf => (hw f hf).expansion
  let d (f : ℂ → ℝ) := if hf : ContDiff ℝ ∞ f then
    Real.exp (-dirichlet f / 6 - boundaryMean f / 3 - fluxMean f / 2 - C f hf) else 1
  refine ⟨d,?_,fun f hf => ⟨C f hf,hC f hf,by simp only [d,dif_pos hf]⟩⟩
  intro f hf
  let N := transport M (hW f hf)
  refine ⟨N,M,?_⟩
  rw [conformal_ratio M N (hW f hf)]
  simp only [d,dif_pos hf,adjustedCoeff,integrated_constant hf]
  congr 2
  ring

/-- With the ordinary trace estimate, the zero-flux finite part is
equivalent to the spectral anomaly, for every genuine spectral ratio. -/
theorem OrdinaryTraceEstimate.anomaly_iff (hw : OrdinaryTraceEstimate)
    {d : (ℂ → ℝ) → ℝ} (hd : IsSpectralRatio d) :
    PolyakovAlvarez d ↔ ZeroFluxLimit := by
  refine ⟨?_,fun h => spectral_anomaly hd (hw.path h)⟩
  intro ha f hf hz
  obtain ⟨e,he,hv⟩ := hw.spectral
  obtain ⟨c,hl,hc⟩ := hv f hf
  have heq := ha.apply f hf hz
  rw [spectral_unique hd he hf,hc,hz,energyDet,Real.exp_eq_exp] at heq
  have h0 : c = 0 := by linarith
  simpa only [h0,Complex.ofReal_zero] using hl

end DiskDet.Sobolev.Spectral

