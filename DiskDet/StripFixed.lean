import DiskDet.StripTimes

/-! Local sufficient conditions for convergence in the fixed strip embedding.
The coupling uses a common signed-time trajectory with speed two. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge CriticalLength
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open scoped BoundedContinuousFunction
namespace Radius
variable {W : Type*} [MeasurableSpace W]

namespace Fixed
variable {S : Type} [MeasurableSpace S] {P : Measure S} {Q : Measure Trajectory}
    {M : ℝ≥0∞} {L : ℕ → Lateral S} {l : Lateral S} {c : ℕ → ℝ}

def Marginals (Q : Measure Trajectory) : Prop :=
  ∀ t : ℝ, MeasurePreserving (fun w : Trajectory => w t) Q (law 0 (2*|t|.toNNReal))

def Located (l : Lateral S) (P : Measure S) : Prop :=
  ∀ k, ∀ᵐ s ∂P, ∀ᵐ u ∂l.part k s, side k u

theorem estimate (hg : Marginals Q) (hs : Located l P) (a : ℝ)
    (hm : ∀ k, (∫⁻ s, l.part k s univ ^ (3/4:ℝ) ∂P) ≤ M) :
    (paths.bands l a).Estimate P Q M := by
  refine ⟨?_,hm⟩
  intro k
  filter_upwards [hs k] with s h
  change ∀ᵐ u ∂l.part k s, _
  filter_upwards [h] with u hu
  refine ⟨drift a * (age k u:ℝ), 2*|stopped k u|.toNNReal,?_,?_⟩
  · rw [NNReal.coe_mul,NNReal.coe_ofNat,Real.coe_toNNReal _ (abs_nonneg _),stopped_eq hu]
    exact mul_le_mul_of_nonneg_left hu.2.2.1 (by norm_num)
  · exact (translated _ (drift a * (age k u:ℝ))).comp (hg (stopped k u))

structure LocalData (P : Measure S) (Q : Measure Trajectory) (M : ℝ≥0∞)
    (c : ℕ → ℝ) (L : ℕ → Lateral S) (l : Lateral S) : Prop where
  finite : M ≠ ∞
  lower : ∀ n, 1 ≤ c n
  upper : ∀ n, c n < 2
  near : ∀ n, 16/7 ≤ (c n)^2
  limit : Tendsto c atTop (𝓝 2)
  radial : Marginals Q
  bands : ∀ n, Located (L n) P
  endpoint : Located l P
  moment : ∀ n k, (∫⁻ s, (L n).part k s univ ^ (3/4:ℝ) ∂P) ≤ M
  lengths : ∀ k, InProbability P (fun n => (L n).onBand k) (l.onBand k)
  nonzero : ∀ n, ∀ᵐ s ∂P, ∃ k, (L n).part k s ≠ 0
  positive : ∀ᵐ s ∂P, ∃ k, l.part k s ≠ 0

variable [IsProbabilityMeasure Q] {Y : S → LocalDual}

theorem LocalData.couple (h : LocalData P Q M c L l) (hy : Measurable Y) :
    Bands.Coupling P Q M c (fun n => paths.bands (L n) (c n)) (paths.bands l 2)
      (fun n => original Y id (c n)) (original Y id 2) where
  budget := h.finite
  lower := h.lower
  upper := h.upper
  near := h.near
  limit := h.limit
  estimate n := estimate h.radial (h.bands n) _ (h.moment n)
  endpoint := estimate h.radial h.endpoint _ (fun k =>
    lateral_endpoint (h.lengths k) (fun n => h.moment n k))
  positive := h.nonzero
  nonzero := h.positive
  field n := original_meas hy measurable_id (c n)
  critical := original_meas hy measurable_id _
  localField := field_limit Y id _ h.limit
  windows := paths.windows_converge (fun n => zero_le_one.trans (h.lower n)) h.limit h.lengths

variable [IsProbabilityMeasure P]

theorem LocalData.disk_limit (h : LocalData P Q M c L l) (hy : Measurable Y) :
    Tendsto (fun n => disk ((h.couple hy).admissible n)) atTop
      (𝓝 (disk (valid_two (records_positive (h.couple hy).endpoint_positive)))) :=
  (h.couple hy).original_chart

end Fixed
end Radius
end DiskDet.TripleAction.Strip
