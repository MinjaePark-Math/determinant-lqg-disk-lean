import DiskDet.Gaussian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-! The Dirichlet-energy calculation for the disk anomaly. On the complex
plane we use the real derivatives in the directions 1 and I. A test supported
in the open disk is extended by zero. The smooth harmonic background can be
extended away from the test; only harmonicity on its support enters. -/

open MeasureTheory Complex InnerProductSpace Metric Filter
open scoped Topology
open scoped RealInnerProductSpace

namespace DiskDet.DirichletEnergy

noncomputable section

private abbrev partialD (v : ℂ) (f : ℂ → ℝ) (z : ℂ) := fderiv ℝ f z v

private theorem partial_smooth {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (v : ℂ) :
    ContDiff ℝ 1 (partialD v f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem test_ibp {h σ : ℂ → ℝ} (hh : ContDiff ℝ 2 h) (hσ : ContDiff ℝ 1 σ)
    (hc : HasCompactSupport σ) (v : ℂ) :
    (∫ z, partialD v h z * partialD v σ z) =
      -(∫ z, partialD v (partialD v h) z * σ z) := by
  have h₁ := partial_smooth hh v
  have h₂ : Continuous (partialD v (partialD v h)) :=
    (h₁.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const
  have h₃ : Continuous (partialD v σ) :=
    (hσ.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (h₂.mul hσ.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (h₁.continuous.mul h₃).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left
  · exact (h₁.continuous.mul hσ.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact h₁.differentiable (by norm_num)
  · exact hσ.differentiable (by norm_num)

private theorem second_partial {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h) (v z : ℂ) :
    partialD v (partialD v h) z = fderiv ℝ (fderiv ℝ h) z v v := by
  have hd := (hh.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  unfold partialD
  rw [fderiv_clm_apply (hd z) (differentiableAt_const (c := v))]
  simp

/-- The mixed term in the Dirichlet energy vanishes for a compactly
supported test. Harmonicity is needed only where the test is nonzero. -/
theorem harmonic_test_energy {h σ : ℂ → ℝ} (hh : ContDiff ℝ 2 h)
    (hσ : ContDiff ℝ 1 σ) (hc : HasCompactSupport σ)
    (harm : ∀ z ∈ Function.support σ, HarmonicAt h z) :
    (∫ z : ℂ, fderiv ℝ h z 1 * fderiv ℝ σ z 1 +
      fderiv ℝ h z I * fderiv ℝ σ z I) = 0 := by
  have hmain (v : ℂ) : Integrable (fun z => partialD v h z * partialD v σ z) := by
    have hd : Continuous (partialD v σ) :=
      (hσ.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const
    exact ((partial_smooth hh v).continuous.mul hd).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v).mul_left
  have hsecond (v : ℂ) : Integrable (fun z => partialD v (partialD v h) z * σ z) := by
    have hd : Continuous (partialD v (partialD v h)) :=
      ((partial_smooth hh v).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const
    exact (hd.mul hσ.continuous).integrable_of_hasCompactSupport hc.mul_left
  rw [integral_add (hmain 1) (hmain I), test_ibp hh hσ hc, test_ibp hh hσ hc,
    ← neg_add, ← integral_add (hsecond 1) (hsecond I)]
  suffices ∀ z, partialD 1 (partialD 1 h) z * σ z + partialD I (partialD I h) z * σ z = 0 by
    simp_rw [this, integral_zero, neg_zero]
  intro z
  by_cases hz : σ z = 0
  · simp [hz]
  have hzero : (Δ h) z = 0 := (harm z hz).2.eq_of_nhds
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hzero
  rw [← add_mul, second_partial hh, second_partial hh]
  simp_all

private theorem localize_background {h σ : ℂ → ℝ}
    (harm : HarmonicOnNhd h (ball 0 1)) (hs : tsupport σ ⊆ ball 0 1) :
    ∃ H : ℂ → ℝ, ContDiff ℝ 2 H ∧ HasCompactSupport H ∧
      ∀ z ∈ tsupport σ, H =ᶠ[𝓝 z] h := by
  obtain ⟨r, ⟨hr, hr'⟩, hsub⟩ := exists_pos_lt_subset_ball zero_lt_one (isClosed_tsupport σ) hs
  obtain ⟨R, hrR, hR⟩ := exists_between hr'
  let χ : ContDiffBump (0 : ℂ) := ⟨r, R, hr, hrR⟩
  let H : ℂ → ℝ := fun z => χ z * h z
  have heq (z) (hz : z ∈ tsupport σ) : H =ᶠ[𝓝 z] h := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (hsub hz)] with w hw
    change χ w = 1 at hw
    simp [H, hw]
  have hH : ContDiff ℝ 2 H := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport (χ : ℂ → ℝ)
    · apply χ.contDiffAt.mul
      apply (harm z _).1
      exact closedBall_subset_ball hR (χ.tsupport_eq ▸ hz)
    · have hz0 := notMem_tsupport_iff_eventuallyEq.mp hz
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hz0] with w hw
      change χ w = 0 at hw
      simp [H, hw]
  exact ⟨H, hH, χ.hasCompactSupport.mul_right, heq⟩

/-- Disk version. No boundary values, extension, or finite global energy
of the harmonic background are required. -/
theorem disk_harmonic_test_energy {h σ : ℂ → ℝ}
    (harm : HarmonicOnNhd h (ball 0 1)) (hσ : ContDiff ℝ 1 σ)
    (hs : tsupport σ ⊆ ball 0 1) :
    (∫ z in ball (0 : ℂ) 1, fderiv ℝ h z 1 * fderiv ℝ σ z 1 +
      fderiv ℝ h z I * fderiv ℝ σ z I) = 0 := by
  obtain ⟨H, hH, _, heq⟩ := localize_background harm hs
  have hc : HasCompactSupport σ := isCompact_closedBall (0 : ℂ) 1 |>.of_isClosed_subset
    (isClosed_tsupport σ) (hs.trans ball_subset_closedBall)
  have hlocal := harmonic_test_energy hH hσ hc (fun z hz =>
    (harmonicAt_congr_nhds (heq z (subset_tsupport σ hz))).mpr (harm z (hs (subset_tsupport σ hz))))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · convert hlocal using 1
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ tsupport σ
    · rw [(heq z hz).fderiv_eq]
    · simp [fderiv_of_notMem_tsupport ℝ hz]
  · intro z hz
    simp [fderiv_of_notMem_tsupport ℝ (fun hmem => hz (hs hmem))]

private theorem compact_test_green {H σ : ℂ → ℝ} (hH : ContDiff ℝ 2 H) (hcH : HasCompactSupport H)
    (hσ : ContDiff ℝ 2 σ) :
    (∫ z : ℂ, H z * (-(Δ σ) z)) =
      ∫ z : ℂ, partialD 1 H z * partialD 1 σ z + partialD I H z * partialD I σ z := by
  have split (v : ℂ) : Integrable (fun z => partialD v H z * partialD v σ z) :=
    ((partial_smooth hH v).continuous.mul (partial_smooth hσ v).continuous).integrable_of_hasCompactSupport
      (hcH.fderiv_apply ℝ v).mul_right
  have hp (v : ℂ) : (∫ z, partialD v H z * partialD v σ z) =
      -(∫ z, partialD v (partialD v σ) z * H z) := by
    simpa only [mul_comm] using test_ibp hσ (hH.of_le (by norm_num)) hcH v
  have hint (v : ℂ) : Integrable (fun z => partialD v (partialD v σ) z * H z) := by
    have hd : Continuous (partialD v (partialD v σ)) :=
      ((partial_smooth hσ v).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const
    exact (hd.mul hH.continuous).integrable_of_hasCompactSupport hcH.mul_left
  rw [integral_add (split 1) (split I), hp, hp, ← neg_add, ← integral_add (hint 1) (hint I),
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  have lap : (Δ σ) z = partialD 1 (partialD 1 σ) z + partialD I (partialD I σ) z := by
    simp [second_partial hσ, laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]
  rw [← add_mul, ← lap]
  ring

/-- Testing a smooth compact disk mode against the positive Laplacian is the
Dirichlet pairing used to define the energy-orthonormal basis. -/
theorem disk_mode_pairing {f σ : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hσ : ContDiff ℝ 2 σ)
    (hs : tsupport f ⊆ ball 0 1) :
    (∫ z in ball (0 : ℂ) 1, f z * (-(Δ σ) z)) =
      ∫ z in ball (0 : ℂ) 1, fderiv ℝ f z 1 * fderiv ℝ σ z 1 +
        fderiv ℝ f z I * fderiv ℝ σ z I := by
  have hc : HasCompactSupport f := isCompact_closedBall (0 : ℂ) 1 |>.of_isClosed_subset
    (isClosed_tsupport f) (hs.trans ball_subset_closedBall)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport (fun h => hz (hs h))])]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    simp [fderiv_of_notMem_tsupport ℝ (fun h => hz (hs h))])]
  exact compact_test_green hf hc hσ

/-- The coefficient test in the manuscript, with its positive Laplacian,
annihilates every harmonic background on the disk. -/
theorem disk_harmonic_laplacian_test {h σ : ℂ → ℝ}
    (harm : HarmonicOnNhd h (ball 0 1)) (hσ : ContDiff ℝ 2 σ)
    (hs : tsupport σ ⊆ ball 0 1) :
    (∫ z in ball (0 : ℂ) 1, h z * (-(Δ σ) z)) = 0 := by
  obtain ⟨H, hH, hcH, heq⟩ := localize_background harm hs
  have hc : HasCompactSupport σ := isCompact_closedBall (0 : ℂ) 1 |>.of_isClosed_subset
    (isClosed_tsupport σ) (hs.trans ball_subset_closedBall)
  have hloc := harmonic_test_energy hH (hσ.of_le (by norm_num)) hc (fun z hz =>
    (harmonicAt_congr_nhds (heq z (subset_tsupport σ hz))).mpr (harm z (hs (subset_tsupport σ hz))))
  have off (z) (hz : z ∉ tsupport σ) : (Δ σ) z = 0 := by
    rw [(laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hz)).eq_of_nhds]
    change (Δ (fun _ : ℂ => (0 : ℝ))) z = 0
    simp [laplacian_eq_iteratedFDeriv_complexPlane]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [off z (fun h => hz (hs h))])]
  rw [← hloc, ← compact_test_green hH hcH hσ]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport σ
  · rw [(heq z hz).eq_of_nhds]
  · simp [off z hz]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Evaluation of the smooth Polyakov--Alvarez energy on a cutoff in the
normalized Dirichlet inner product. The unnormalized integral of the squared
gradient is 2π times the squared Hilbert norm. -/
theorem anomaly_orthonormal {N : ℕ} {e : Fin N → E} (he : Orthonormal ℝ e)
    (x : Fin N → ℝ) :
    Real.exp (-(2 * Real.pi * ‖∑ i, x i • e i‖ ^ 2) / (12 * Real.pi)) =
      Gaussian.anomaly x := by
  have hs : ‖∑ i, x i • e i‖ ^ 2 = Gaussian.energy x := by
    rw [← real_inner_self_eq_norm_sq]
    simpa [Gaussian.energy, sq] using he.inner_sum x x Finset.univ
  rw [hs, Gaussian.anomaly]
  congr 1
  field_simp [Real.pi_ne_zero]
  ring

end
end DiskDet.DirichletEnergy
