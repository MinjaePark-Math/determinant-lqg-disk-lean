import DiskDet.CircleDefect

/-! # Simultaneous absence of atoms of subcritical circle chaos

A bump around a putative atom forces either a nonnegligible barrier loss
or a nonnegligible mass of close pairs. Both errors are controlled by a
single random variable independent of the location of the atom.
-/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open HarmonicMass HalfPlane
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] prob_std

variable (c : Chart) {ι : Type} [Fintype ι]

open UniformEmbedding ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Barrier

theorem atom_le_bump (μ : FiniteMeasure Boundary) (l : ℕ) (u : Boundary) :
    (μ : Measure Boundary) {u} ≤ ∫⁻ z, asTest (bump l u) z ∂(μ : Measure Boundary) := by
  have h (z : Boundary) : ({u} : Set Boundary).indicator (fun _ => (1 : ℝ≥0∞)) z ≤
      asTest (bump l u) z := by
    by_cases hz : z ∈ ({u} : Set Boundary)
    · rw [indicator_of_mem hz,asTest,bump,thickenedIndicator_one _ _ hz,ENNReal.coe_one]
    · simp [hz]
  have he := lintegral_mono (μ := (μ : Measure Boundary)) h
  rw [lintegral_indicator (measurableSet_singleton _),setLIntegral_const,one_mul] at he
  exact he

theorem atom_cost (a b : ℝ) (l n : ℕ) (x : ℕ → ℝ) (u : Boundary) {t : ℝ≥0∞}
    (h : t + t < raw a n (asTest (bump l u)) x) :
    min t (t*t) ≤ defect a b l n x := by
  let f := asTest (bump l u)
  have hf := asTest_meas (bump l u)
  have hf' := bump_le l u
  have hr := raw_finite a n hf' x
  have ht := test_finite a b l n hf' x
  have hd := close_test a b l n hf hf' x
  have hg := test_raw a b l n hf x
  rw [reading,retained,edist_dist,Real.dist_eq,abs_of_nonneg
    (sub_nonneg.mpr ((ENNReal.toReal_le_toReal ht hr).mpr hg)),
    ← ENNReal.toReal_sub_of_le hg hr,ENNReal.ofReal_toReal
      (ne_of_lt (lt_of_le_of_lt tsub_le_self (lt_top_iff_ne_top.mpr hr)))] at hd
  unfold defect
  by_cases he : t ≤ test a b l n f x
  · exact (min_le_right _ _).trans (le_add_left ((mul_le_mul' he he).trans
      (bump_square a b l n x u)))
  apply (min_le_left _ _).trans
  apply le_add_right
  apply le_of_not_gt
  intro hsmall
  have hv := (tsub_le_iff_right.mp hd).trans (add_le_add hsmall.le (le_of_not_ge he))
  exact h.not_ge hv

theorem no_atoms_of_weak_limit {a : ℝ} (ha : 0 < a) (ha' : a < 2)
    {C : (ℕ → ℝ) → FiniteMeasure Boundary} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x))) :
    ∀ᵐ x ∂Pstd, NoAtoms (C x : Measure Boundary) := by
  obtain ⟨b,hab,hb⟩ := choose_barrier ha ha'
  filter_upwards [hl,defect_zero ha hab hb hs] with x hx he
  constructor
  intro u
  by_contra h
  let d := (C x : Measure Boundary) {u}
  have hd : d ≠ ⊤ := measure_ne_top _ _
  have hp : 0 < d.toReal := ENNReal.toReal_pos h hd
  let t := ENNReal.ofReal (d.toReal/3)
  have ht : 0 < t := ENNReal.ofReal_pos.mpr (by positivity)
  have hlt : t+t < d := by
    unfold t
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hd]
    linarith
  have hbot (l : ℕ) : min t (t*t) ≤ liminf (fun i => defect a b l (s i) x) atTop := by
    have h1 := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hx (bump l u)
    have h2 := h1.eventually (lt_mem_nhds (hlt.trans_le (atom_le_bump (C x) l u)))
    have h3 : (fun _ => min t (t*t)) ≤ᶠ[atTop] (fun i => defect a b l (s i) x) :=
      h2.mono fun i hi => atom_cost a b l (s i) x u hi
    simpa using liminf_le_liminf h3
  have hv := liminf_le_liminf (show (fun _ => min t (t*t)) ≤ᶠ[atTop]
      (fun l => liminf (fun i => defect a b l (s i) x) atTop) from Eventually.of_forall hbot)
  rw [liminf_const,he] at hv
  exact (lt_min ht (ENNReal.mul_pos ht.ne' ht.ne')).not_ge hv

theorem circle_measure {a : ℝ} (ha : 0 < a) (ha' : a < 2) :
    ∃ C : (ℕ → ℝ) → FiniteMeasure Boundary,
      Measurable (fun x => (C x : Measure Boundary)) ∧
      (∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i ∧ r i < 1), Tendsto r atTop (𝓝 1) →
        CriticalLength.InProbability Pstd
          (fun i => radialMeasure arcLaw a (hr i).1 (hr i).2) C) ∧
      (Pstd).bind (fun x => (C x : Measure Boundary)) = arcLaw ∧
      ∀ᵐ x ∂Pstd, (C x : Measure Boundary).support = univ ∧ NoAtoms (C x : Measure Boundary) := by
  obtain ⟨s,C,hs,hm,hl,_,hf⟩ := subcritical_exists ha ha'
  refine ⟨C,hm,fun r hr ht => ?_,intensity ha ha' hs.tendsto_atTop hm hl,
    hf.and (no_atoms_of_weak_limit ha ha' hs.tendsto_atTop hl)⟩
  exact Arbitrary.arbitrary_sequence ha ha' hs.tendsto_atTop hl (fun i => ⟨r i,hr i⟩) ht

end Barrier

end Chart
end DiskDet.Sobolev

