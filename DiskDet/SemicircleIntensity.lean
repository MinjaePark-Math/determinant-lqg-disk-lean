import DiskDet.SemicircleConservation

/-! # The unnormalized subcritical Wick limit has arclength intensity -/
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

local instance : IsProbabilityMeasure (lineLaw.map edge) :=
  Measure.isProbabilityMeasure_map edge_cont.measurable.aemeasurable

theorem wick_intensity_of_limit (ha : 0 < a) (ha' : a < 2)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {C : Ω → M₀}
    (hm : Measurable (fun ω => (C ω : Measure Boundary)))
    (hl : ∀ᵐ x ∂freeSource, Tendsto (fun i => wickCircle B a (delta (s i)) x) atTop (𝓝 (C x))) :
    freeSource.bind (fun ω => (C ω : Measure Boundary)) = lineLaw.map edge := by
  let μ := freeSource.bind (fun ω => (C ω : Measure Boundary))
  have hμ : μ univ = 1 := by
    unfold μ
    rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
    exact wick_mass_preserved B ha ha' hs hm hl
  letI : IsProbabilityMeasure μ := ⟨hμ⟩
  have h (f : BTest) : (∫⁻ z, (f z : ℝ≥0∞) ∂μ) ≤ ∫⁻ z, (f z : ℝ≥0∞) ∂lineLaw.map edge := by
    let F := fun i ω => ∫⁻ z, (f z : ℝ≥0∞) ∂(wickCircle B a (delta (s i)) ω : Measure Boundary)
    have he (i) : (∫⁻ ω, F i ω ∂freeSource) = ∫⁻ z, (f z : ℝ≥0∞) ∂lineLaw.map edge := by
      rw [← wickCircle_intensity B (delta_pos (s i)) a,
        Measure.lintegral_bind (wickCircle_meas B (delta_pos (s i)) a).aemeasurable
          f.continuous.measurable.coe_nnreal_ennreal.aemeasurable]
    have hF (i) : Measurable (F i) :=
      (Measure.measurable_lintegral f.continuous.measurable.coe_nnreal_ennreal).comp
        (wickCircle_meas B (delta_pos (s i)) a)
    have hf := lintegral_liminf_le (μ := freeSource) hF
    simp only [he,liminf_const] at hf
    unfold μ
    rw [Measure.lintegral_bind hm.aemeasurable f.continuous.measurable.coe_nnreal_ennreal.aemeasurable]
    apply le_trans _ hf
    apply lintegral_mono_ae
    filter_upwards [hl] with x hx
    exact (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hx f).liminf_eq.ge
  change μ = lineLaw.map edge
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  apply le_antisymm (h f)
  obtain ⟨c,g,hg,he⟩ := normalize_test f
  let F : BTest := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => c - f z,continuous_const.sub f.continuous⟩
  have hsum (ν : Measure Boundary) [IsProbabilityMeasure ν] :
      (∫⁻ z, (f z : ℝ≥0∞) ∂ν) + (∫⁻ z, (F z : ℝ≥0∞) ∂ν) = c := by
    rw [← lintegral_add_left f.continuous.measurable.coe_nnreal_ennreal]
    have hc (z) : (f z : ℝ≥0∞) + F z = c := by
      rw [← ENNReal.coe_add,ENNReal.coe_inj]
      change f z + (c - f z) = c
      apply add_tsub_cancel_of_le
      rw [he]
      exact mul_le_of_le_one_right' (hg z)
    simp_rw [hc]
    simp
  have hc := (hsum (lineLaw.map edge)).trans (hsum μ).symm
  have hfin : (∫⁻ z, (F z : ℝ≥0∞) ∂μ) ≠ ⊤ :=
    ne_of_lt ((le_add_self).trans_lt ((hsum μ).trans_lt ENNReal.coe_lt_top))
  exact (ENNReal.le_of_add_le_add_right hfin
    ((add_le_add le_rfl (h F)).trans hc.le))

/-- At exponent one, the already identified radial limit computes
the pushforward of the deterministic Cayley measure. -/
theorem lineLaw_map (basis : SmoothBasis) : lineLaw.map edge = arcLaw := by
  have ha : (1:ℝ) ∈ Ioo (0:ℝ) 2 := by constructor <;> norm_num
  obtain ⟨s,hs,hl⟩ := full_wick_weak basis ha (by norm_num) delta_pos delta_shrink id strictMono_id
  exact (wick_intensity_of_limit basis ha.1 ha.2 hs.tendsto_atTop
    (radialCircle_meas ha) hl).symm.trans (radialCircle_intensity ha)

theorem subcritical_semicircle_intensity (ha : 0 < a) (ha' : a < 2) :
    ∃ C : Ω → M₀, Measurable (fun ω => (C ω : Measure Boundary)) ∧
      freeSource.bind (fun ω => (C ω : Measure Boundary)) = arcLaw ∧
      ∀ v : ℕ → ℝ, (∀ n, 0 < v n) → Tendsto v atTop (𝓝[>] 0) →
        CriticalLength.InProbability freeSource (fun n => wickCircle B a (v n)) C ∧
        CriticalLength.InProbability freeSource (fun n => arcLength B a (v n))
          (fun ω => stretch a 0 • C ω) := by
  obtain ⟨C,hm,h⟩ := subcritical_semicircle_limit B ha ha'
  obtain ⟨s,hs,hl⟩ := (h delta delta_pos delta_shrink).1 id strictMono_id
  exact ⟨C,hm,(wick_intensity_of_limit B ha ha' hs.tendsto_atTop hm hl).trans
    (lineLaw_map B),h⟩

end DiskDet.Semicircle
end
