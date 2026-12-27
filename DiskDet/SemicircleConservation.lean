import DiskDet.SemicircleSubcritical

/-! # Convergence in mean on the original Gaussian space and conservation of expected mass -/
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding Barrier
local notation "Ω" => FreeSample
local notation "M₀" => FiniteMeasure Boundary
local instance : Nonempty Boundary := ⟨pole⟩
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

variable (B : SmoothBasis) {a : ℝ} {w : ℕ → ℝ}

theorem mean_of_cauchy {F : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hm : ∀ i, Measurable (F i)) (hl : ∀ᵐ ω ∂freeSource, Tendsto (fun i => F i ω) atTop (𝓝 (G ω)))
    (hc : ∀ s t : ℕ → ℕ, Tendsto s atTop atTop → Tendsto t atTop atTop →
      Tendsto (fun i => ∫⁻ ω, edist (F (s i) ω) (F (t i) ω) ∂freeSource) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, edist (F n ω) (G ω) ∂freeSource) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let D := fun i j => ∫⁻ ω, edist (F i ω) (F j ω) ∂freeSource
  obtain ⟨N,hN⟩ := double_tail D hc ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  have hf := lintegral_liminf_le (μ := freeSource) (fun i => (hm n).edist (hm i))
  have hb : D n ≤ᶠ[atTop] fun _ => ε := (eventually_ge_atTop N).mono fun i hi => hN n hn i hi
  refine le_trans ?_ (hf.trans ((liminf_le_liminf hb).trans_eq (liminf_const ε)))
  apply lintegral_mono_ae
  filter_upwards [hl] with ω hω
  exact (tendsto_const_nhds.edist hω).liminf_eq.ge

variable {s : ℕ → ℕ} {C : Ω → M₀}

theorem wick_mean_of_limit (ha : 0 < a) (ha' : a < 2) (hs : Tendsto s atTop atTop)
    (hl : ∀ᵐ x ∂freeSource, Tendsto (fun i => wickCircle B a (delta (s i)) x) atTop (𝓝 (C x)))
    (f : BTest) (hf : ∀ z, f z ≤ 1) :
    Tendsto (fun i => ∫⁻ ω, edist (wickReading B a (delta (s i)) (asTest f) ω)
        ((C ω).testAgainstNN f : ℝ) ∂freeSource) atTop (𝓝 0) := by
  refine mean_of_cauchy (fun i => wickReading_meas B (delta_pos _) a f) ?_ ?_
  · filter_upwards [hl] with ω hω
    simp_rw [wickReading_eq]
    exact NNReal.tendsto_coe.mpr (FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp hω f)
  · intro u v hu hv
    exact wickReading_cauchy B ha ha' (asTest_meas f) (fun z => ENNReal.coe_le_one_iff.mpr (hf z))
      ((delta_shrink.comp hs).comp hu) ((delta_shrink.comp hs).comp hv)

theorem wick_mass_preserved (ha : 0 < a) (ha' : a < 2) (hs : Tendsto s atTop atTop)
    (hm : Measurable (fun ω => (C ω : Measure Boundary)))
    (hl : ∀ᵐ x ∂freeSource, Tendsto (fun i => wickCircle B a (delta (s i)) x) atTop (𝓝 (C x))) :
    (∫⁻ ω, (C ω : Measure Boundary) univ ∂freeSource) = 1 := by
  let M := fun (i : ℕ) (ω : Ω) => (wickCircle B a (delta (s i)) ω : Measure Boundary) univ
  let L := fun ω => (C ω : Measure Boundary) univ
  have hM (i) : Measurable (M i) :=
    (Measure.measurable_coe MeasurableSet.univ).comp (wickCircle_meas B (delta_pos _) a)
  have hL : Measurable L := (Measure.measurable_coe MeasurableSet.univ).comp hm
  have he (i) : (∫⁻ ω, M i ω ∂freeSource) = 1 := by
    have h := congrArg (fun μ : Measure Boundary => μ univ)
      (wickCircle_intensity B (delta_pos (s i)) a)
    dsimp only at h
    rw [Measure.bind_apply MeasurableSet.univ (wickCircle_meas B (delta_pos _) a).aemeasurable,
      Measure.map_apply edge_cont.measurable MeasurableSet.univ,preimage_univ,measure_univ] at h
    exact h
  apply le_antisymm
  · have hf := lintegral_liminf_le (μ := freeSource) hM
    simp only [he,liminf_const] at hf
    apply le_trans _ hf
    apply lintegral_mono_ae
    filter_upwards [hl] with ω hω
    have h := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hω (1 : BTest)
    have ht : Tendsto (fun i => M i ω) atTop (𝓝 (L ω)) := by simpa [M,L] using h
    exact ht.liminf_eq.ge
  · have hdist : Tendsto (fun i => ∫⁻ ω, edist (M i ω).toReal (L ω).toReal ∂freeSource)
        atTop (𝓝 0) := by
      have h := wick_mean_of_limit B ha ha' hs hl (1 : BTest) (fun _ => le_rfl)
      simp only [wickReading_eq,FiniteMeasure.testAgainstNN_one,FiniteMeasure.mass] at h
      simpa only [M,L,ENNReal.coe_toNNReal] using h
    have ht := hdist.const_add (∫⁻ ω, L ω ∂freeSource)
    rw [add_zero] at ht
    apply ge_of_tendsto ht
    apply Eventually.of_forall
    intro i
    rw [← he i,← lintegral_add_left hL]
    apply lintegral_mono
    intro ω
    change M i ω ≤ L ω + edist (M i ω).toReal (L ω).toReal
    rw [edist_dist,Real.dist_eq,← ENNReal.ofReal_toReal (show L ω ≠ ⊤ from measure_ne_top _ _)]
    simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _)]
    exact (ENNReal.ofReal_toReal (show M i ω ≠ ⊤ from measure_ne_top _ _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self ((M i ω).toReal - (L ω).toReal)]))

end DiskDet.Semicircle
end
