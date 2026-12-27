import DiskDet.WeylGluing
import DiskDet.SpectralDisk

/-! # Recovering the absolute flat determinant from averaged insertions alone -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

theorem constant_variation {P : Coeff} {c p : ℝ}
    (h : WeightedExpansion (shifted flat c) P) (hp : 2 < p) :
    insertNumerator (shifted flat c) P p = weylDivisor c p * (poles p * zeta flat p) := by
  have hs : 1 < (p:ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hz : zeta (shifted flat c) p = Complex.exp (2*c*(p:ℂ)) * zeta flat p := by
    exact ((system (shifted flat c)).zeta_eq ((system flat).shift c) hs).trans
      (System.zeta_shift c (system flat) hs)
  have he : zeta (shifted flat c) p - zeta flat p = 2*(p:ℂ) * J (shifted flat c) p := by
    rw [J]
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using
      zeta_variation (shifted flat c) (show 1 < p by linarith)
  rw [hz,← sub_one_mul,← divisor_identity,mul_assoc] at he
  have hn : (2:ℂ) * p ≠ 0 := mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr (by linarith : p ≠ 0))
  rw [insert_agrees h hp,← mul_left_cancel₀ hn he]
  ring

theorem PathHeat.flat_numerator (hw : PathHeat) : Nonempty (system flat).Numerator := by
  choose P hP _ using fun c => hw _ (shifted flat c)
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

theorem PathHeat.anomaly (hw : PathHeat) :
    ∃ d : (ℂ → ℝ) → ℝ, IsSpectralRatio d ∧ PolyakovAlvarez d := by
  classical
  obtain ⟨M⟩ := hw.flat_numerator
  have ex (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) :
      ∃ r : ℝ, ∃ N : (system hf).Numerator, (r:ℂ) = N.determinant / M.determinant := by
    obtain ⟨Q,hQ,_⟩ := hw f hf
    let N := transport M hQ
    refine ⟨(N.determinant / M.determinant).re,N,?_⟩
    rw [conformal_ratio M N hQ,Complex.ofReal_re]
  let d := fun f => if h : ContDiff ℝ ∞ f then (ex f h).choose else 1
  have hd : IsSpectralRatio d := by
    intro f hf
    obtain ⟨N,h⟩ := (ex f hf).choose_spec
    refine ⟨N,M,?_⟩
    simpa only [d,dif_pos hf] using h
  exact ⟨d,hd,spectral_anomaly hd hw⟩

theorem PathHeat.disk (h : PathHeat) (B : SmoothBasis) :
    ∃ det : (ℂ → ℝ) → ℝ, IsSpectralRatio det ∧
      ∀ p q b d : ℝ, 0 < p → 0 < q → 0 < b → 0 < d →
        Conclusions B q d
          (fun n m => (diskLaw B p b).withDensity (diskWeight B det p q b d n m))
          (fun n m => cutoffCentered B n m p q b d) := by
  obtain ⟨det,hd,ha⟩ := h.anomaly
  exact ⟨det,hd,fun _ _ _ _ hp hq hb hd' => disk_weighting B ha hp hq hb hd'⟩

end DiskDet.Sobolev.Spectral

