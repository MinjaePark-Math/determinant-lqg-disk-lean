import DiskDet.ModeDensity

/-! # The spectral diagonal as an integrable density on the disk -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

variable {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} (S : System hσ) {t : ℝ}

/-- Spectral sum against planar area, including the metric volume density. -/
def System.heatDiagonal (t : ℝ) (z : ℂ) : ℝ :=
  ∑' i, S.modeDensity i z * Real.exp (-S.eigen i*t)

theorem System.diagonal_nonneg (t : ℝ) (z : ℂ) : 0 ≤ S.heatDiagonal t z :=
  tsum_nonneg fun i => mul_nonneg (S.mode_nonneg i z) (Real.exp_pos _).le

theorem System.test_diagonal (ht : 0 < t) {g : ℂ → ℝ} (hg : Continuous g) :
    HasSum (fun i => (∫ z in D, g z * S.modeDensity i z) * Real.exp (-S.eigen i*t))
      (∫ z in D, g z * S.heatDiagonal t z) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
  let F (i : ℕ) (z : ℂ) := g z * (S.modeDensity i z * Real.exp (-S.eigen i*t))
  have hb (i : ℕ) : ∀ᵐ z ∂volume.restrict D,
      ‖F i z‖ ≤ C * (S.modeDensity i z * Real.exp (-S.eigen i*t)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet D from measurableSet_ball)]
      with z hz
    unfold F
    rw [norm_mul,Real.norm_eq_abs (S.modeDensity i z * _),
      abs_of_nonneg (mul_nonneg (S.mode_nonneg i z) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (hC z (Metric.ball_subset_closedBall hz))
      (mul_nonneg (S.mode_nonneg i z) (Real.exp_pos _).le)
  have hi (i : ℕ) : IntegrableOn (fun z => C * (S.modeDensity i z * Real.exp (-S.eigen i*t))) D :=
    ((S.mode_integrable i).mul_const _).const_mul _
  have hF (i : ℕ) : Integrable (F i) (volume.restrict D) :=
    (hi i).mono' (hg.aestronglyMeasurable.mul
      ((S.mode_integrable i).mul_const _).aestronglyMeasurable) (hb i)
  have hsum : Summable fun i => ∫ z in D, ‖F i z‖ := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      ((S.heat_series ht).summable.mul_left C)
    intro i
    exact (integral_mono_ae (hF i).norm (hi i) (hb i)).trans_eq (by
      rw [integral_const_mul,integral_mul_const,S.mode_mass,one_mul])
  have h := hasSum_integral_of_summable_integral_norm hF hsum
  have he (i : ℕ) : (∫ z in D, F i z) = (∫ z in D, g z * S.modeDensity i z) *
      Real.exp (-S.eigen i*t) := by simp only [F,← mul_assoc,integral_mul_const]
  simp only [he] at h
  simpa only [F,tsum_mul_left,System.heatDiagonal] using h

theorem System.diagonal_mass (ht : 0 < t) :
    ∫ z in D, S.heatDiagonal t z = S.heat t := by
  have h := S.test_diagonal ht (continuous_const (y := (1:ℝ)))
  simp only [one_mul,S.mode_mass] at h
  exact h.unique (S.heat_series ht)

theorem System.diagonal_integrable (ht : 0 < t) :
    IntegrableOn (S.heatDiagonal t) D := by
  apply Integrable.of_integral_ne_zero
  rw [S.diagonal_mass ht]
  exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) (le_hasSum (S.heat_series ht) 0
    (fun _ _ => (Real.exp_pos _).le)))

theorem inserted_integral {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) (ht : 0 < t) :
    insertedHeat hf a t =
      ↑(∫ z in D, f z * (system (ray hf a)).heatDiagonal t z) := by
  have h := (system (ray hf a)).test_diagonal ht hf.continuous
  simp only [System.mode_expectation hf (system (ray hf a))] at h
  apply (inserted_series hf a ht).unique
  simpa only [Complex.ofReal_mul,heatWeight] using Complex.hasSum_ofReal.mpr h

end DiskDet.Sobolev.Spectral

