import DiskDet.SemicircleTestLimit

/-! # Weak convergence of the full regularization on the coupled Gaussian space -/
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => FreeSample
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

open Barrier
local instance : Nonempty Boundary := ⟨pole⟩
open scoped NNReal BoundedContinuousFunction
local notation "M" => FiniteMeasure Boundary
variable (B : SmoothBasis) {a : ℝ} {v : ℕ → ℝ}

theorem common_zero_free (F : ℕ → ℕ → Ω → ℝ≥0∞)
    (hm : ∀ j n, Measurable (F j n))
    (hz : ∀ j, Tendsto (fun i => ∫⁻ x, F j i x ∂freeSource) atTop (𝓝 0)) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ᵐ x ∂freeSource, ∀ j, Tendsto (fun i => F j (v i) x) atTop (𝓝 0) := by
  have h (k : ℕ) : ∀ᶠ i in atTop, ∀ j ∈ (↑(Finset.range (k+1)) : Set ℕ),
      (∫⁻ x, F j i x ∂freeSource) ≤ ENNReal.ofReal (delta k) := by
    rw [eventually_all_finite (Finset.range (k+1)).finite_toSet]
    intro j _
    exact (hz j).eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr (delta_pos k)))
  choose N hN using fun k => eventually_atTop.1 (h k)
  let v (k : ℕ) := k + (Finset.range (k+1)).sup N
  have hv : StrictMono v := by
    intro i j hij
    have hsub : Finset.range (i+1) ⊆ Finset.range (j+1) := Finset.range_mono (by omega)
    exact Nat.add_lt_add_of_lt_of_le hij (Finset.sup_mono hsub)
  have he (i) : N i ≤ v i :=
    (Finset.le_sup (f := N) (Finset.mem_range.mpr (by omega : i < i+1))).trans (Nat.le_add_left _ _)
  refine ⟨v,hv,ae_all_iff.mpr fun j => ?_⟩
  have hd (k) : (∫⁻ x, F j (v (k+j)) x ∂freeSource) ≤ ENNReal.ofReal (delta k) :=
    (hN (k+j) _ (he _) j (Finset.mem_range.mpr (by omega))).trans
      (ENNReal.ofReal_le_ofReal (delta_anti (by omega)))
  have hfin : (∫⁻ x, ∑' k, F j (v (k+j)) x ∂freeSource) ≠ ⊤ := by
    rw [lintegral_tsum (fun k => (hm j _).aemeasurable)]
    apply ne_of_lt
    apply (ENNReal.tsum_le_tsum hd).trans_lt
    simp only [delta]
    simpa using (lt_top_iff_ne_top.mpr (series (t := 1) one_pos 0))
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum (fun k => hm j (v (k+j)))) hfin] with x hx
  apply (tendsto_add_atTop_iff_nat j).mp
  have ht := ENNReal.tendsto_sum_nat_add _ hx.ne
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le _)
  intro i
  simpa only [zero_add] using (ENNReal.le_tsum (f := fun k => F j (v (k+i+j)) x) 0)


theorem coupled_weak {ν : ℕ → Ω → M} {μ : Ω → M}
    (hm : ∀ i, Measurable (fun ω => (ν i ω : Measure Boundary)))
    (hm' : Measurable (fun ω => (μ ω : Measure Boundary)))
    (hl : ∀ g : Boundary → ℝ, Continuous g →
      Tendsto (fun i => ∫⁻ ω, edist (evalTest g (ν i) ω) (evalTest g μ ω) ∂freeSource)
        atTop (𝓝 0)) :
    CriticalLength.InProbability freeSource ν μ := by
  intro u hu
  let g := fun j z => (sampleTest j z : ℝ)
  have hc (j : ℕ) : Continuous (g j) := (sampleTest j).continuous.subtype_val
  let F := fun j i ω => edist (evalTest (g j) (ν (u i)) ω) (evalTest (g j) μ ω)
  have hf (j i) : Measurable (F j i) :=
    (evalTest_meas (hm _) (hc j)).edist (evalTest_meas hm' (hc j))
  obtain ⟨s,hs,h⟩ := common_zero_free F hf (fun j => (hl _ (hc j)).comp hu.tendsto_atTop)
  refine ⟨s,hs,?_⟩
  filter_upwards [h] with ω hω
  apply dense_limit
  intro j
  apply NNReal.tendsto_coe.mp
  have he (ρ : M) : (ρ.testAgainstNN (sampleTest j) : ℝ) = ∫ z, g j z ∂(ρ : Measure Boundary) := by
    rw [← ENNReal.coe_toReal,FiniteMeasure.testAgainstNN_coe_eq,
      BoundedContinuousFunction.toReal_lintegral_coe_eq_integral]
  simp_rw [he]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h' := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp (hω j)
  simpa only [F,Function.comp_def,edist_dist,ENNReal.toReal_ofReal dist_nonneg,
    ENNReal.toReal_zero,evalTest] using h'

theorem full_wick_weak (ha : a ∈ Ioo (0:ℝ) 2) (ha' : a^2 < 2)
    (hv : ∀ n, 0 < v n) (ht : Tendsto v atTop (𝓝[>] 0)) :
    CriticalLength.InProbability freeSource (fun n => wickCircle B a (v n)) (radialCircle ha) := by
  apply coupled_weak (fun n => wickCircle_meas B (hv n) a) (radialCircle_meas ha)
  intro g hg
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (full_circle_L1 B ha ha' hg hv ht)
  rw [ENNReal.ofReal_zero] at h
  apply h.congr'
  filter_upwards with i
  have h1 := evalTest_integrable (wickCircle_meas B (hv i) a) (wickCircle_intensity B (hv i) a) hg
  have h2 := evalTest_integrable (radialCircle_meas ha) (radialCircle_intensity ha) hg
  have hi : Integrable (fun ω => |evalTest g (wickCircle B a (v i)) ω -
      evalTest g (radialCircle ha) ω|) freeSource := (h1.sub h2).abs
  simp only [edist_dist,Real.dist_eq]
  exact ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => abs_nonneg _)

theorem radial_nonzero (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ ω ∂freeSource, radialCircle ha ω ≠ 0 := by
  have hm : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
    measurePreserving_snd
  filter_upwards [hm.quasiMeasurePreserving.ae (Shift.circle_support ha)] with ω h
  change (radialCircle ha ω : Measure Boundary).support = univ at h
  intro he
  rw [he,show ((0:M) : Measure Boundary) = 0 from rfl,Measure.support_zero] at h
  exact Set.univ_nonempty.ne_empty h.symm

theorem coupled_normalize {ν : ℕ → Ω → M} {μ : Ω → M}
    (hl : CriticalLength.InProbability freeSource ν μ) (hz : ∀ᵐ ω ∂freeSource, μ ω ≠ 0) :
    CriticalLength.InProbability freeSource (fun n ω => (ν n ω).normalize)
      (fun ω => (μ ω).normalize) := by
  intro u hu
  obtain ⟨s,hs,h⟩ := hl u hu
  refine ⟨s,hs,?_⟩
  filter_upwards [h,hz] with ω hω hn
  exact FiniteMeasure.tendsto_normalize_of_tendsto hω hn

/-- The Wick approximation, divided by its own total mass, has the same
weak limit as the normalized circle chaos built from the harmonic sequence. -/
theorem normalized_wick_weak (ha : a ∈ Ioo (0:ℝ) 2) (ha' : a^2 < 2)
    (hv : ∀ n, 0 < v n) (ht : Tendsto v atTop (𝓝[>] 0)) :
    CriticalLength.InProbability freeSource (fun n ω => (wickCircle B a (v n) ω).normalize)
      (fun ω => (Shift.circle ha ω.2).normalize) :=
  coupled_normalize (full_wick_weak B ha ha' hv ht) (radial_nonzero ha)

end DiskDet.Semicircle
end
