import DiskDet.SemicircleRemove
import DiskDet.SemicircleBoundary

/-! # Semicircle length equals radial harmonic chaos on the original sample
throughout the subcritical interval. -/
open MeasureTheory Filter Topology Set Real
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding Barrier
local notation "Ω" => FreeSample
local notation "Pstd" => Loops.coordinateLaw 1
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 110000
local instance : Nonempty Boundary := ⟨pole⟩
variable (B : SmoothBasis) {a : ℝ} {v : ℕ → ℝ}

theorem subcritical_wick_radial (ha : a ∈ Ioo (0:ℝ) 2) {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) (ht : Tendsto w atTop (𝓝[>] 0)) :
    CriticalLength.InProbability freeSource (fun n => wickCircle B a (w n)) (radialCircle ha) := by
  obtain ⟨s,hs,hl⟩ := Shift.circle_subseq ha
  have hp : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd := measurePreserving_snd
  choose c g hg he using fun j => normalize_test (sampleTest j)
  let F := fun j i (x : Ω) => edist (wickReading B a (delta (s i)) (asTest (g j)) x)
    (Barrier.reading a (s i) (asTest (g j)) x.2)
  have hm (j i) : Measurable (F j i) :=
    (wickReading_meas B (delta_pos _) a (g j)).edist
      ((Barrier.raw_meas a (s i) (asTest_meas (g j))).ennreal_toReal.comp measurable_snd)
  obtain ⟨v,hv,h⟩ := common_zero_free F hm (fun j =>
    wick_radial_mean B ha.1 ha.2 (asTest_meas (g j)) (fun z => ENNReal.coe_le_one_iff.mpr (hg j z))
      (fun i => delta_pos (s i)) (delta_shrink.comp hs.tendsto_atTop) hs.tendsto_atTop)
  refine wick_weak_of_limit B ha.1 ha.2 (hs.tendsto_atTop.comp hv.tendsto_atTop) ?_ hw ht
  filter_upwards [h,hp.quasiMeasurePreserving.ae hl] with x hx hc
  apply dense_limit
  intro j
  simp_rw [he j,FiniteMeasure.testAgainstNN_smul]
  have htest := (FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp hc (g j)).comp
    hv.tendsto_atTop
  have hlim : Tendsto (fun i => (wickCircle B a (delta (s (v i))) x).testAgainstNN (g j)) atTop
      (𝓝 ((radialCircle ha x).testAgainstNN (g j))) := by
    apply NNReal.tendsto_coe.mp
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h2 := tendsto_iff_dist_tendsto_zero.mp (NNReal.tendsto_coe.mpr htest)
    have h1 := hx j
    simp only [F,wickReading_eq,Barrier.reading_eq] at h1
    have hr := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp h1
    simp only [Function.comp_def,edist_dist,ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_zero] at hr
    have hh := hr.add h2
    rw [zero_add] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => dist_nonneg) (fun i => dist_triangle _ _ _)
  exact hlim.const_smul (c j)

theorem subcritical_arcLength_weak (ha : a ∈ Ioo (0:ℝ) 2)
    (hv : ∀ n, 0 < v n) (ht : Tendsto v atTop (𝓝[>] 0)) :
    CriticalLength.InProbability freeSource (fun n => arcLength B a (v n)) (lengthLimit ha) := by
  intro u hu
  obtain ⟨s,hs,h⟩ := subcritical_wick_radial B ha hv ht u hu
  have he := ae_all_iff.mpr (fun n => arcLength_bounds B ha.1 (hv n))
  refine ⟨s,hs,?_⟩
  filter_upwards [he,h] with ω hω hω'
  exact squeeze_weak (((tendsto_nhdsWithin_iff.mp ht).1.comp hu.tendsto_atTop).comp
    hs.tendsto_atTop) hω' (fun i => hω (u (s i)))

/-- The same sample of harmonic coefficients gives the normalized limit.
The positive factor coming from the chart and diagonal variance cancels. -/
theorem normalized_subcritical_arcLength_weak (ha : a ∈ Ioo (0:ℝ) 2)
    (hv : ∀ n, 0 < v n) (ht : Tendsto v atTop (𝓝[>] 0)) :
    CriticalLength.InProbability freeSource (fun n ω => (arcLength B a (v n) ω).normalize)
      (fun ω => (Barrier.Shift.circle ha ω.2).normalize) := by
  have hz : ∀ᵐ ω ∂freeSource, lengthLimit ha ω ≠ 0 :=
    (radial_nonzero ha).mono fun ω h => scaled_nonzero h (stretch_pos a 0)
  intro u hu
  obtain ⟨s,hs,h⟩ := coupled_normalize (subcritical_arcLength_weak B ha hv ht) hz u hu
  refine ⟨s,hs,?_⟩
  filter_upwards [h,normalized_lengthLimit ha] with ω hω he
  rw [← he]
  exact hω


open ModeChange.Subcritical PerimeterDimension
variable (ha : a ∈ Ioo (0:ℝ) 2)

theorem subcritical_arcLength_harmonic {v : ℕ → ℝ}
    (hv : ∀ n, 0 < v n) (ht : Tendsto v atTop (𝓝[>] 0)) :
    CriticalLength.InProbability freeSource (fun n => arcLength B a (v n))
      (fun ω => fromHarmonic B ha (freeHarmonic ω)) := by
  intro u hu
  obtain ⟨s,hs,h⟩ := subcritical_arcLength_weak B ha hv ht u hu
  refine ⟨s,hs,?_⟩
  filter_upwards [h,length_from_harmonic B ha] with ω hω he
  rw [← he]
  exact hω

/-- The normalized identity in Lemma A.2, with support, absence of atoms
and full-mass dimension, for every subcritical exponent. -/
theorem subcritical_boundary_chaos :
    (∀ v : ℕ → ℝ, (∀ n, 0 < v n) → Tendsto v atTop (𝓝[>] 0) →
      CriticalLength.InProbability freeSource (fun n => arcLength B a (v n)) (lengthLimit ha)) ∧
    (∀ᵐ ω ∂freeSource,
      unit (lengthLimit ha ω) = unit (Shift.circle ha ω.2) ∧
      fullMassDimension (unit (Shift.circle ha ω.2)) = ENNReal.ofReal (1-a^2/4) ∧
      (Shift.circle ha ω.2 : Measure Boundary).support = univ ∧
      NoAtoms (Shift.circle ha ω.2 : Measure Boundary)) := by
  refine ⟨fun _ hv ht => subcritical_arcLength_weak B ha hv ht,?_⟩
  filter_upwards [length_properties ha,radial_properties ha] with ω h k
  exact ⟨h.2.2.1,(unit_dim _).trans k.2.2,k.1,k.2.1⟩

end DiskDet.Semicircle
end
