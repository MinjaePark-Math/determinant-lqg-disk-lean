import DiskDet.StripReflection

/-! Fixed-coordinate convergence on the original free-field space,
under the radial reflection and translation hypotheses. -/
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
open Semicircle Real
local notation "B" => BoundaryPoint
local notation "FM" => FiniteMeasure BoundaryPoint
local notation "Flow" => C(ℝ,ℝ)

namespace Projection
variable (p : Projection)
variable {a : ℝ}

open FunctionField

def traceMap : C(Motion × ↥Sobolev.D,ℝ) where
  toFun z := z.1 (time z.2.val)
  continuous_toFun := continuous_fst.eval (clock_cont.comp continuous_snd)

def Y (x : FreeSample) :=
  localCode (Upper.pinField p.basis x) - toLocal (traceMap.curry (p.path x))

theorem Y_meas : Measurable p.Y :=
  (measurable_localCode.comp (Upper.measurable_pinField p.basis)).sub
    ((toLocal_cont.comp traceMap.curry.continuous).measurable.comp p.meas)

theorem Y_read (x : FreeSample) (t : Test) :
    localRead t (p.Y x) = readTest t (Upper.pinField p.basis x) -
      ∫ z in Sobolev.D, p.path x (time z) * t.val z := by
  rw [Y,map_sub,localRead_code,toLocal_read]
  congr 1
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  dsimp only
  rw [zeroExtend,dif_pos hz]
  rfl

variable {Q : Measure Trajectory} {c : ℕ → ℝ}

structure Symmetries (p : Projection) (Q : Measure Trajectory) (c : ℕ → ℝ) : Prop where
  radial : Marginals Q
  subcritical : ∀ n, c n ∈ Ioo (0:ℝ) 2
  near : ∀ n, 2-c n ≤ 1/128
  limit : Tendsto c atTop (𝓝 2)
  reflect : ∀ n, p.Reflected (c n) (low (subcritical n))
  cover : ∀ n, Covered freeSource (p.lateral (c n) (low (subcritical n)))

variable {p}

theorem Symmetries.estimates (h : Symmetries p Q c) :
    ∃ M : ℝ≥0∞, LocalData freeSource Q M c
      (fun n => p.lateral (c n) (low (h.subcritical n))) (p.lateral 2 high) := by
  obtain ⟨M,hM,hm⟩ := p.uniform_moment
  exact ⟨M,hM,fun n => by linarith [h.near n],fun n => (h.subcritical n).2,
    fun n => by nlinarith [h.near n],h.limit,h.radial,fun n => p.located _ _,p.located _ _,
    fun n => hm (h.subcritical n) (h.near n) (h.reflect n) (h.cover n),
    p.bands_converge h.subcritical h.limit,
    fun n => (p.subcritical (h.subcritical n)).mono fun _ hx => hx.1,
    p.endpoint.mono fun _ hx => hx.1⟩

variable [IsProbabilityMeasure Q]

theorem Symmetries.coupling (h : Symmetries p Q c) :
    Bands.Coupling freeSource Q h.estimates.choose c
      (fun n => paths.bands (p.lateral (c n) (low (h.subcritical n))) (c n))
      (paths.bands (p.lateral 2 high) 2)
      (fun n => original p.Y id (c n)) (original p.Y id 2) :=
  h.estimates.choose_spec.couple p.Y_meas

theorem Symmetries.original_limit (h : Symmetries p Q c) :
    Tendsto (fun n => disk (h.coupling.admissible n)) atTop
      (𝓝 (disk (valid_two (records_positive h.coupling.endpoint_positive)))) :=
  h.coupling.original_chart

theorem Symmetries.marked_limit (h : Symmetries p Q c) :
    Tendsto (fun n => representative target (weyl_meas target) (c n)
        (disk (h.coupling.admissible n))) atTop
      (𝓝 (representative target (weyl_meas target) 2
        (disk (valid_two (records_positive h.coupling.endpoint_positive))))) :=
  h.coupling.selected_limit (p.endpoint.mono fun _ hx => hx.2)

end Projection
end Fixed
end Radius
end DiskDet.TripleAction.Strip
