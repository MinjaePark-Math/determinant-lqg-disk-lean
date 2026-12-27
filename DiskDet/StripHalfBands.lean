import DiskDet.StripCentral

/-! Stationarity of each half band in law suffices. The separation between
the two halves is allowed to grow. -/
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

open Semicircle Palm.MarkLimit Real
local notation "Pstd" => Loops.coordinateLaw 1
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

namespace Fixed
open DiameterGreen.Grid
variable (A : SmoothBasis) {a : ℝ}

def right : Set BoundaryPoint := {u | 0 ≤ time u.val}

theorem right_meas : MeasurableSet right := by
  apply measurableSet_le measurable_const
  unfold time
  fun_prop

def EachHalf (l : Lateral FreeSample) : Prop :=
  ∀ k, ∀ E : Set BoundaryPoint, E = right ∨ E = rightᶜ →
    freeSource.map (fun x => l.part k x E) = freeSource.map (fun x => l.part 0 x E)

theorem half_bound {l : Lateral FreeSample} {M : ℝ≥0∞}
    (h : EachHalf l) (hM : (∫⁻ x, l.part 0 x univ^(3/4:ℝ) ∂freeSource) ≤ M) (k : ℕ) :
    (∫⁻ x, l.part k x univ^(3/4:ℝ) ∂freeSource) ≤ M + M := by
  have hs (E : Set BoundaryPoint) (he : E = right ∨ E = rightᶜ) :
      (∫⁻ x, l.part k x E^(3/4:ℝ) ∂freeSource) ≤ M := by
    have hm : MeasurableSet E := he.elim (fun h => h.symm ▸ right_meas)
      (fun h => h.symm ▸ right_meas.compl)
    have hp : Measurable (fun x : ℝ≥0∞ => x ^ (3/4:ℝ)) := measurable_id.pow_const _
    have hg := congrArg (fun μ => ∫⁻ x, x^(3/4:ℝ) ∂μ) (h k E he)
    dsimp only at hg
    rw [lintegral_map hp ((l.part k).measurable_coe hm),
      lintegral_map hp ((l.part 0).measurable_coe hm)] at hg
    rw [hg]
    exact (lintegral_mono fun _ =>
      ENNReal.rpow_le_rpow (measure_mono (subset_univ E)) (by norm_num)).trans hM
  have he (x) : l.part k x univ = l.part k x right + l.part k x rightᶜ :=
    (measure_add_measure_compl right_meas).symm
  simp_rw [he]
  refine (lintegral_mono fun x => ENNReal.rpow_add_le_add_rpow
    (l.part k x right) (l.part k x rightᶜ) (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).trans ?_
  rw [lintegral_add_left (((l.part k).measurable_coe right_meas).pow_const _)]
  exact add_le_add (hs _ (Or.inl rfl)) (hs _ (Or.inr rfl))

structure Stationary (A : SmoothBasis) (c : ℕ → ℝ) : Prop where
  subcritical : ∀ n, c n ∈ Ioo (0:ℝ) 2
  near : ∀ n, 2-c n ≤ 1/128
  limit : Tendsto c atTop (𝓝 2)
  halves : ∀ n, EachHalf ((projection A).lateral (c n) (low (subcritical n)))

variable {A} {c : ℕ → ℝ}

theorem Stationary.local_control (h : Stationary A c) :
    ∃ M : ℝ≥0∞, LocalData freeSource (driver A) M c
      (fun n => (projection A).lateral (c n) (low (h.subcritical n)))
      ((projection A).lateral 2 high) := by
  obtain ⟨M,hM,hm⟩ := central_moment A
  let p := projection A
  exact ⟨M+M,ENNReal.add_ne_top.mpr ⟨hM,hM⟩,
    fun n => by linarith [h.near n],fun n => (h.subcritical n).2,
    fun n => by nlinarith [h.near n],h.limit,driver_law A,fun n => p.located _ _,p.located _ _,
    fun n => half_bound (h.halves n) (hm (h.subcritical n) (h.near n)),
    p.bands_converge h.subcritical h.limit,
    fun n => (p.subcritical (h.subcritical n)).mono fun _ hx => hx.1,
    p.endpoint.mono fun _ hx => hx.1⟩

end Fixed
end Radius
end DiskDet.TripleAction.Strip
