import DiskDet.SobolevDisk
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Complex mixed moments on the disk

The annihilator of the mixed monomials is stable under multiplication
by continuous functions on the closed disk, by Stone–Weierstrass.
Smooth testing then identifies the function almost everywhere.
-/
open Filter MeasureTheory Metric Topology
open scoped ComplexConjugate
noncomputable section
namespace DiskDet.Sobolev.Neumann

private abbrev K := ↥(closedBall (0 : ℂ) 1)
private abbrev μ : Measure ℂ := volume.restrict D

private def clip (z : ℂ) : K :=
  ⟨(closedBall (0 : ℂ) 1).indicator id z, by
    by_cases hz : z ∈ closedBall (0 : ℂ) 1
    · simp [hz]
    · simp [hz]⟩

private theorem measurable_clip : Measurable clip :=
  (measurable_id.indicator measurableSet_closedBall).subtype_mk

private theorem clip_ae : ∀ᵐ z ∂μ, (clip z : ℂ) = z := by
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact Set.indicator_of_mem (ball_subset_closedBall hz) id

private def mono (a b : ℕ) (z : ℂ) := z ^ a * conj z ^ b

private def NullMoments (g : ℂ → ℂ) : Prop :=
  ∀ a b : ℕ, Integrable (fun z => g z * mono a b z) μ ∧
    (∫ z, g z * mono a b z ∂μ) = 0

private theorem test_integrable {g : ℂ → ℂ} (hg : Integrable g μ) (f : C(K, ℂ)) :
    Integrable (fun z => f (clip z) * g z) μ :=
  hg.bdd_mul (f.continuous.measurable.comp measurable_clip).aestronglyMeasurable
    ⟨‖f‖, fun z => f.norm_coe_le_norm (clip z)⟩

private theorem test_continuous {g : ℂ → ℂ} (hg : Integrable g μ) :
    Continuous (fun f : C(K, ℂ) => ∫ z, f (clip z) * g z ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro f
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun u : C(K, ℂ) => fun z => u (clip z) * g z)
    (f := fun z => f (clip z) * g z)
    (fun z => (‖f‖ + 1) * ‖g z‖)
    (Eventually.of_forall fun u => (test_integrable hg u).aestronglyMeasurable) ?_
    (hg.norm.const_mul _) ?_
  · filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖f‖ < ‖f‖ + 1 by linarith))] with u hu
    refine ae_of_all _ fun z => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((u.norm_coe_le_norm (clip z)).trans hu.le) (norm_nonneg _)
  · exact ae_of_all _ fun z =>
      ((continuous_eval_const (clip z)).continuousAt.tendsto).mul_const (g z)

private def Preserves (f : C(K, ℂ)) : Prop :=
  ∀ g : ℂ → ℂ, NullMoments g → NullMoments (fun z => f (clip z) * g z)

private theorem preserves_const (c : ℂ) : Preserves (ContinuousMap.const K c) := by
  intro g hg a b
  simp only [ContinuousMap.const_apply, mul_assoc]
  refine ⟨(hg a b).1.const_mul c, ?_⟩
  rw [integral_const_mul, (hg a b).2, mul_zero]

private theorem preserves_id :
    Preserves (ContinuousMap.restrict (closedBall (0 : ℂ) 1) (ContinuousMap.id ℂ)) := by
  intro g hg a b
  have h : (fun z => (clip z : ℂ) * g z * mono a b z) =ᵐ[μ]
      (fun z => g z * mono (a+1) b z) := by
    filter_upwards [clip_ae] with z hz
    rw [hz, mono, mono, pow_succ]
    ring
  exact ⟨(hg (a+1) b).1.congr h.symm, (integral_congr_ae h).trans (hg (a+1) b).2⟩

private theorem preserves_star_id :
    Preserves (star (ContinuousMap.restrict (closedBall (0 : ℂ) 1) (ContinuousMap.id ℂ))) := by
  intro g hg a b
  have h : (fun z => conj (clip z : ℂ) * g z * mono a b z) =ᵐ[μ]
      (fun z => g z * mono a (b+1) z) := by
    filter_upwards [clip_ae] with z hz
    rw [hz, mono, mono, pow_succ]
    ring
  exact ⟨(hg a (b+1)).1.congr h.symm, (integral_congr_ae h).trans (hg a (b+1)).2⟩

private theorem preserves_add (f h : C(K, ℂ)) (hf : Preserves f) (hh : Preserves h) :
    Preserves (f + h) := by
  intro g hg a b
  simp only [ContinuousMap.add_apply, add_mul]
  have h₁ := hf g hg a b
  have h₂ := hh g hg a b
  refine ⟨h₁.1.add h₂.1, ?_⟩
  rw [integral_add h₁.1 h₂.1, h₁.2, h₂.2, add_zero]

private theorem preserves_mul (f h : C(K, ℂ)) (hf : Preserves f) (hh : Preserves h) :
    Preserves (f * h) := by
  intro g hg
  simp only [ContinuousMap.mul_apply, mul_assoc]
  exact hf _ (hh g hg)

private theorem preserves_limit (f : C(K, ℂ)) (hf : ∃ᶠ h in 𝓝 f, Preserves h) :
    Preserves f := by
  intro g hg a b
  have hi := (hg a b).1
  simp only [mul_assoc]
  refine ⟨test_integrable hi f, ?_⟩
  have hclosed := isClosed_eq (test_continuous hi) (continuous_const (y := (0 : ℂ)))
  apply Filter.Frequently.mem_of_closed _ hclosed
  exact hf.mono fun h hh => by simpa only [mul_assoc] using (hh g hg a b).2

private theorem preserves_all (f : C(K, ℂ)) : Preserves f :=
  ContinuousMap.induction_on_of_compact preserves_const preserves_id preserves_star_id
    preserves_add preserves_mul preserves_limit f

/-- Mixed moments against all complex monomials determine an integrable
density on the open unit disk. -/
theorem zero_of_integrable_moments (g : ℂ → ℂ) (hg : Integrable g (volume.restrict D))
    (h : ∀ a b : ℕ, (∫ z in D, g z * (z ^ a * conj z ^ b)) = 0) :
    ∀ᵐ z ∂volume.restrict D, g z = 0 := by
  have hnull : NullMoments g := by
    intro a b
    refine ⟨?_, h a b⟩
    simp_rw [mul_comm (g _)]
    apply hg.bdd_mul' (c := 1) (by unfold mono; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hz' := (mem_ball_zero_iff.mp hz).le
    rw [mono, norm_mul, norm_pow, norm_pow, Complex.norm_conj]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hz') (by positivity)
      (pow_le_one₀ (norm_nonneg _) hz')
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.locallyIntegrable
  intro φ hφ _
  let f : C(K, ℂ) := ⟨fun z => (φ z : ℂ), by have := hφ.continuous; fun_prop⟩
  have he := (preserves_all f g hnull 0 0).2
  simp only [mono, pow_zero, mul_one] at he
  refine (integral_congr_ae ?_).trans he
  filter_upwards [clip_ae] with z hz
  change φ z • g z = (φ (clip z) : ℂ) * g z
  rw [hz, Complex.real_smul]

/-- An L² function orthogonal to every mixed monomial vanishes almost
everywhere on the disk. -/
theorem zero_of_moments (g : ℂ → ℂ) (hg : MemLp g 2 (volume.restrict D))
    (h : ∀ a b : ℕ, (∫ z in D, g z * (z ^ a * conj z ^ b)) = 0) :
    ∀ᵐ z ∂volume.restrict D, g z = 0 := by
  letI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact zero_of_integrable_moments g (hg.integrable (by norm_num)) h

end DiskDet.Sobolev.Neumann

