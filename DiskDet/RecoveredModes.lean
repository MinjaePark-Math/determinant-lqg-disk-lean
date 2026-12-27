import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-!
# Recovery from the target harmonic filtration (Corollary 4.10)

The conditional perimeter is specified by its integrals against continuous
functions on a compact metric boundary. A countable dense family suffices to
choose a single exceptional set for all continuous test functions.
-/

open MeasureTheory Filter Topology TopologicalSpace
open scoped BoundedContinuousFunction ProbabilityTheory NNReal
namespace DiskDet.RecoveredModes
noncomputable section

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m)

/-- The bounded transform avoids a first-moment assumption on the additive constant. -/
def constantAt (μ : Measure Ω) (C : Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.tan ((condExp (ℱ n) μ (fun x => Real.arctan (C x))) ω)

/-- The terminal harmonic sigma-algebra determines the additive constant. -/
theorem constant_tendsto {C : Ω → ℝ} (hC : Measurable[⨆ n, ℱ n] C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => constantAt ℱ μ C n ω) atTop (𝓝 (C ω)) := by
  have hm : StronglyMeasurable[⨆ n, ℱ n] (fun x => Real.arctan (C x)) :=
    (Real.continuous_arctan.measurable.comp hC).stronglyMeasurable
  have hi : Integrable (fun x => Real.arctan (C x)) μ := by
    refine (integrable_const (Real.pi / 2)).mono'
      (hm.mono (iSup_le fun n => ℱ.le n)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  filter_upwards [hi.tendsto_ae_condExp hm] with ω hω
  have ht := (Real.continuousAt_tan.mpr (Real.cos_arctan_pos (C ω)).ne').tendsto.comp hω
  rw [Real.tan_arctan] at ht
  exact ht

variable {B : Type*} [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]

def test (f : C(B, ℝ)) (ν : ProbabilityMeasure B) : ℝ := ∫ b, f b ∂ν.toMeasure

omit [BorelSpace B] in
private theorem bound (f : C(B, ℝ)) (ν : ProbabilityMeasure B) : ‖test f ν‖ ≤ ‖f‖ := by
  exact (norm_integral_le_of_norm_le_const (μ := ν.toMeasure)
    (ae_of_all _ fun b => f.norm_coe_le_norm b)).trans (by simp)

private theorem compare (f g : C(B, ℝ)) (ν : ProbabilityMeasure B) :
    dist (test f ν) (test g ν) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  have he : test f ν - test g ν = test (f - g) ν := by
    unfold test
    rw [← integral_sub (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
    rfl
  rw [he]
  exact bound _ _

/-- Weak convergence follows from just countably many real tests. -/
theorem weak_of_dense {νs : ℕ → ProbabilityMeasure B} {ν : ProbabilityMeasure B}
    (h : ∀ k, Tendsto (fun n => test (denseSeq C(B, ℝ) k) (νs n)) atTop
      (𝓝 (test (denseSeq C(B, ℝ) k) ν))) : Tendsto νs atTop (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  let f := F.toContinuousMap
  change Tendsto (fun n => test f (νs n)) atTop (𝓝 (test f ν))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq C(B, ℝ)) f
    (ε / 3) (by positivity)
  let g := denseSeq C(B, ℝ) k
  filter_upwards [Metric.tendsto_nhds.mp (h k) (ε / 3) (by positivity)] with n hn
  change dist (test g (νs n)) (test g ν) < ε / 3 at hn
  change dist f g < ε / 3 at hk
  have h1 := (compare f g (νs n)).trans_lt hk
  have h2 := (compare f g ν).trans_lt hk
  rw [dist_comm] at h2
  exact (dist_triangle _ (test g (νs n)) _).trans_lt
    (by linarith [dist_triangle (test g (νs n)) (test g ν) (test f ν)])

private theorem continuous_test (f : C(B, ℝ)) : Continuous (test f) := by
  let F := BoundedContinuousFunction.ofNormedAddCommGroup f f.continuous ‖f‖ f.norm_coe_le_norm
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction F

/-- Recovery of the random probability measure in the weak topology. The
conditional barycenter identity may have a different null set for every test. -/
theorem perimeter_tendsto {ν : Ω → ProbabilityMeasure B} {νs : ℕ → Ω → ProbabilityMeasure B}
    (hν : StronglyMeasurable[⨆ n, ℱ n] ν)
    (hb : ∀ n (f : C(B, ℝ)), (test f ∘ νs n) =ᵐ[μ] condExp (ℱ n) μ (test f ∘ ν)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => νs n ω) atTop (𝓝 (ν ω)) := by
  have h (f : C(B, ℝ)) : ∀ᵐ ω ∂μ, Tendsto (fun n => test f (νs n ω)) atTop (𝓝 (test f (ν ω))) := by
    have hm : StronglyMeasurable[⨆ n, ℱ n] (test f ∘ ν) :=
      (continuous_test f).comp_stronglyMeasurable hν
    have hi : Integrable (test f ∘ ν) μ :=
      (integrable_const ‖f‖).mono' (hm.mono (iSup_le fun n => ℱ.le n)).aestronglyMeasurable
        (ae_of_all _ fun ω => bound f (ν ω))
    filter_upwards [hi.tendsto_ae_condExp hm, ae_all_iff.mpr (fun n => hb n f)] with ω ht he
    exact ht.congr' (Eventually.of_forall fun n => (he n).symm)
  filter_upwards [ae_all_iff.mpr (fun k => h (denseSeq C(B, ℝ) k))] with ω hω
  exact weak_of_dense hω

/-- On the coupling of the projected disks, convergence in probability of the
centered field suffices. The harmonic cutoff may go to infinity at any rate.
The common harmonic modes allow the same reconstructed data on both sides. -/
theorem joint_recovery {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Ω → ℝ} (hC : Measurable[⨆ n, ℱ n] C)
    {ν : Ω → ProbabilityMeasure B} {νs : ℕ → Ω → ProbabilityMeasure B}
    (hν : StronglyMeasurable[⨆ n, ℱ n] ν)
    (hb : ∀ n (f : C(B, ℝ)), (test f ∘ νs n) =ᵐ[μ] condExp (ℱ n) μ (test f ∘ ν))
    (hνs : ∀ n, StronglyMeasurable (νs n))
    {X : ℕ → Ω → E} {Y : Ω → E}
    (hX : ∀ n, StronglyMeasurable (X n)) (hXY : TendstoInMeasure μ X atTop Y)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) (c : E)
    (F : E × ProbabilityMeasure B →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, F (X n ω + constantAt ℱ μ C (M n) ω • c, νs (M n) ω) ∂μ)
      atTop (𝓝 (∫ ω, F (Y ω + C ω • c, ν ω) ∂μ)) := by
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨r, hr, he⟩ := (hXY.comp hu).exists_seq_tendsto_ae
  refine ⟨r, ?_⟩
  have ht := (hM.comp hu).comp hr.tendsto_atTop
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
  · intro i
    have hm (n : ℕ) : StronglyMeasurable (constantAt ℱ μ C n) := by
      unfold constantAt
      have hm : Measurable Real.tan := by
        simp_rw [show Real.tan = fun x => Real.sin x / Real.cos x from
          funext Real.tan_eq_sin_div_cos]
        exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
      exact (hm.comp (stronglyMeasurable_condExp.mono (ℱ.le n)).measurable).stronglyMeasurable
    exact (F.continuous.comp_stronglyMeasurable
      (((hX _).add ((hm _).smul stronglyMeasurable_const)).prodMk (hνs _))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => ae_of_all _ fun _ => F.norm_coe_le_norm _
  · filter_upwards [he, constant_tendsto ℱ (μ := μ) hC, perimeter_tendsto ℱ hν hb] with ω hw hc hp
    exact F.continuous.continuousAt.tendsto.comp
      ((hw.add ((hc.comp ht).smul_const c)).prodMk_nhds (hp.comp ht))

end
end DiskDet.RecoveredModes
