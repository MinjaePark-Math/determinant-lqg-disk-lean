import DiskDet.SemicircleMeasurable

/-! # The background-charge semicircle length converges for all subcritical exponents -/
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

theorem wick_weak_of_limit (ha : 0 < a) (ha' : a < 2)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {C : Ω → M₀}
    (hl : ∀ᵐ x ∂freeSource, Tendsto (fun i => wickCircle B a (delta (s i)) x) atTop (𝓝 (C x)))
    (hw : ∀ n, 0 < w n) (ht : Tendsto w atTop (𝓝[>] 0)) :
    CriticalLength.InProbability freeSource (fun n => wickCircle B a (w n)) C := by
  intro u hu
  choose c g hg he using fun j => normalize_test (sampleTest j)
  let F := fun j n x => edist (wickReading B a (w (u n)) (asTest (g j)) x)
    (wickReading B a (delta (s n)) (asTest (g j)) x)
  have hm (j n) : Measurable (F j n) :=
    (wickReading_meas B (hw _) a (g j)).edist
      (wickReading_meas B (delta_pos _) a (g j))
  obtain ⟨v,hv,h⟩ := common_zero_free F hm (fun j =>
    wickReading_cauchy B ha ha' (asTest_meas (g j)) (fun z => ENNReal.coe_le_one_iff.mpr (hg j z))
      (ht.comp hu.tendsto_atTop) (delta_shrink.comp hs))
  refine ⟨v,hv,?_⟩
  filter_upwards [h,hl] with x hx hc
  apply dense_limit
  intro j
  simp_rw [he j,FiniteMeasure.testAgainstNN_smul]
  have htest := (FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp hc (g j)).comp
    hv.tendsto_atTop
  have hlim : Tendsto (fun i => (wickCircle B a (w (u (v i))) x).testAgainstNN (g j)) atTop
      (𝓝 ((C x).testAgainstNN (g j))) := by
    apply NNReal.tendsto_coe.mp
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h2 := tendsto_iff_dist_tendsto_zero.mp (NNReal.tendsto_coe.mpr htest)
    have h1 := hx j
    simp only [F,wickReading_eq] at h1
    have hr := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp h1
    simp only [Function.comp_def,edist_dist,ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_zero] at hr
    have hh := hr.add h2
    rw [zero_add] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => dist_nonneg) (fun i => dist_triangle _ _ _)
  exact hlim.const_smul (c j)


/-- The same random measure works for every deterministic sequence of
positive radii tending to zero. This statement includes the background
charge and the half-plane length element. -/
theorem subcritical_semicircle_limit (ha : 0 < a) (ha' : a < 2) :
    ∃ C : Ω → M₀, Measurable (fun ω => (C ω : Measure Boundary)) ∧
      ∀ v : ℕ → ℝ, (∀ n, 0 < v n) → Tendsto v atTop (𝓝[>] 0) →
        CriticalLength.InProbability freeSource (fun n => wickCircle B a (v n)) C ∧
        CriticalLength.InProbability freeSource (fun n => arcLength B a (v n))
          (fun ω => stretch a 0 • C ω) := by
  obtain ⟨s,C,hs,hm,hl⟩ := measurable_wick_subsequence B ha ha'
  refine ⟨C,hm,fun v hv ht => ?_⟩
  have hwick := wick_weak_of_limit B ha ha' hs.tendsto_atTop hl hv ht
  refine ⟨hwick,?_⟩
  intro u hu
  obtain ⟨k,hk,h⟩ := hwick u hu
  have he := ae_all_iff.mpr (fun n => arcLength_bounds B ha (hv n))
  refine ⟨k,hk,?_⟩
  filter_upwards [he,h] with ω hω hω'
  exact squeeze_weak (((tendsto_nhdsWithin_iff.mp ht).1.comp hu.tendsto_atTop).comp
    hk.tendsto_atTop) hω' (fun i => hω (u (k i)))

end DiskDet.Semicircle
end
