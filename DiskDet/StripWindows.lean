import DiskDet.StripFinite
import DiskDet.StripDiagonal

/-! Restricting to finitely many bands and removing the truncation. -/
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

namespace Bands
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
local notation "FM" => FiniteMeasure BoundaryPoint

variable (b : Bands S T BoundaryPoint) (a : ℝ)

def head (N : ℕ) (x : S × T) : Measure BoundaryPoint := ∑ k ∈ Finset.range N, b.piece a k x

theorem head_apply (N : ℕ) (x : S × T) (s : Set BoundaryPoint) :
    b.head a N x s = ∑ k ∈ Finset.range N, b.piece a k x s := by
  induction N with
  | zero => simp [head]
  | succ n ih =>
    unfold head at *
    rw [Finset.sum_range_succ,Measure.add_apply,ih,Finset.sum_range_succ]

theorem head_meas (N : ℕ) : Measurable (b.head a N) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [head_apply]
  exact Finset.measurable_sum _ fun k _ =>
    (Measure.measurable_coe hs).comp (b.piece_meas a k)

private theorem partial_sum (g : ℕ → ℝ≥0∞) (N : ℕ) :
    (∑ i ∈ Finset.range N, g i) + ∑' i, g (i + N) = ∑' i, g i :=
  by
    have hh : Tendsto (fun n : ℕ => N + n) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_add_left i N) tendsto_id
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat' (f := g) hh, ENNReal.add_iSup]
    refine iSup_congr fun n => ?_
    rw [Finset.sum_range_add]
    simp_rw [Nat.add_comm N]

private theorem split_series {E : Type*} [MeasurableSpace E] (f : ℕ → Measure E) (N : ℕ) :
    (∑ k ∈ Finset.range N, f k) + Measure.sum (fun k => f (k+N)) = Measure.sum f := by
  apply Measure.ext
  intro s hs
  have hh (n : ℕ) : (∑ k ∈ Finset.range n, f k) s = ∑ k ∈ Finset.range n, f k s := by
    induction n with
    | zero => simp
    | succ i hi =>
      rw [Finset.sum_range_succ,Measure.add_apply,hi,Finset.sum_range_succ]
  simp only [Measure.add_apply,hh,Measure.sum_apply_of_countable]
  exact partial_sum (fun k => f k s) N

theorem split_at (N : ℕ) (x : S × T) :
    b.head a N x + b.tail a N x = b.tail a 0 x :=
  split_series (fun k => b.piece a k x) N

def window (N : ℕ) (x : S × T) := clip (b.head a N x)
def outside (N : ℕ) (x : S × T) := clip (b.tail a N x)
def total (x : S × T) := b.outside a 0 x

theorem window_meas (N : ℕ) : Measurable (b.window a N) := clip_meas.comp (b.head_meas a N)
theorem total_meas : Measurable (b.total a) := clip_meas.comp (b.tail_meas a 0)

theorem total_spec {x : S × T} (h : IsFiniteMeasure (b.tail a 0 x)) :
    (finite (b.total a x)).toMeasure = b.tail a 0 x :=
  clip_spec h.measure_univ_lt_top

theorem partition (N : ℕ) {x : S × T} (h : IsFiniteMeasure (b.tail a 0 x)) :
    finite (b.window a N x) + finite (b.outside a N x) = finite (b.total a x) := by
  have ht := h.measure_univ_lt_top
  rw [← b.split_at a N x,Measure.add_apply] at ht
  have hg := ENNReal.add_lt_top.mp ht
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_add,window,outside,clip_spec hg.1,clip_spec hg.2,
    b.total_spec a h,b.split_at]

theorem outside_zero {D : ℕ → Bands S T BoundaryPoint} {c : ℕ → ℝ} {N : ℕ → ℕ} {x : S × T}
    (h : ∀ i, IsFiniteMeasure ((D i).tail (c i) 0 x))
    (ht : Tendsto (fun i => (D i).tail (c i) (N i) x univ) atTop (𝓝 0)) :
    Tendsto (fun i => finite ((D i).outside (c i) (N i) x)) atTop (𝓝 (0 : FM)) := by
  apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
  apply ENNReal.tendsto_coe.mp
  rw [ENNReal.coe_zero]
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  have hu := (h i).measure_univ_lt_top
  rw [← (D i).split_at (c i) (N i) x,Measure.add_apply] at hu
  dsimp only
  rw [FiniteMeasure.ennreal_mass,outside,clip_spec (ENNReal.add_lt_top.mp hu).2]

theorem window_limit {x : S × T} (h : IsFiniteMeasure (b.tail a 0 x)) :
    Tendsto (fun i => b.window a i x) atTop (𝓝 (b.total a x)) := by
  have hh := h.measure_univ_lt_top
  simp only [tail,Measure.sum_apply _ MeasurableSet.univ,Nat.add_zero] at hh
  have ht : Tendsto (fun i => b.tail a i x univ) atTop (𝓝 0) := by
    simp only [tail,Measure.sum_apply _ MeasurableSet.univ]
    exact ENNReal.tendsto_sum_nat_add _ hh.ne
  exact remove_tail (fun i => b.partition a i h)
    (outside_zero (D := fun _ => b) (c := fun _ => a) (N := id) (fun _ => h) ht)

end Bands
end Radius
end DiskDet.TripleAction.Strip
