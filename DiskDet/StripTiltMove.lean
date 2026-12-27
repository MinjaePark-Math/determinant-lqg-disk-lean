import DiskDet.StripTiltPath

/-! Transport both sequences of the free source by the same Cameron–Martin change of law. -/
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
open Semicircle Real DiameterGreen DiameterGreen.Grid DiameterGreen.Sampling
variable {A : SmoothBasis} {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

namespace Direction
variable (L : Direction A)

local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

abbrev Index := ℕ ⊕ ℕ ⊕ Unit

def probe (X : Ω → ℝ) : Index → Ω → ℝ :=
  Sum.elim (fun i ω => ω.1 i) (Sum.elim (fun i ω => ω.2 i) (fun _ => X))

theorem probe_meas {X : Ω → ℝ} (hm : Measurable X) (i : Index) : Measurable (probe X i) := by
  rcases i with n|n|_
  · exact (measurable_pi_apply n).comp measurable_fst
  · exact (measurable_pi_apply n).comp measurable_snd
  exact hm

theorem probe_linear {X : Ω → ℝ} (h : LinearNoise X) (i : Index) : LinearNoise (probe X i) := by
  have hc (n : ℕ) : GaussianSeries.coord n ∈ firstChaos :=
    coordSpan.le_topologicalClosure (Submodule.subset_span (mem_range_self n))
  have he (n : ℕ) : ⇑(GaussianSeries.coord n) =ᵐ[Pstd] fun ω => ω n := by
    unfold GaussianSeries.coord
    exact MemLp.coeFn_toLp _
  have hp : MeasurePreserving (@Prod.fst (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd := measurePreserving_fst
  have hq : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd := measurePreserving_snd
  rcases i with n|n|_
  · refine ⟨_,0,hc n,firstChaos.zero_mem,?_⟩
    filter_upwards [hp.quasiMeasurePreserving.ae (he n),
      hq.quasiMeasurePreserving.ae (Lp.coeFn_zero ℝ 2 Pstd)] with ω h₁ h₂
    rw [h₁,h₂,Pi.zero_apply,add_zero]
    rfl
  · refine ⟨0,_,firstChaos.zero_mem,hc n,?_⟩
    filter_upwards [hq.quasiMeasurePreserving.ae (he n),
      hp.quasiMeasurePreserving.ae (Lp.coeFn_zero ℝ 2 Pstd)] with ω h₁ h₂
    rw [h₁,h₂,Pi.zero_apply,zero_add]
    rfl
  exact h

def move (u : ℝ) (ω : Ω) : Ω :=
  (fun n => ω.1 n - u * covariance (fun z : Ω => z.1 n) L.Y freeSource,
   fun n => ω.2 n - u * covariance (fun z : Ω => z.2 n) L.Y freeSource)

theorem move_meas (u : ℝ) : Measurable (L.move u) :=
  (measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_fst).sub measurable_const).prodMk
  (measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_snd).sub measurable_const)

theorem move_joint (u : ℝ) {X : Ω → ℝ} (hm : Measurable X) (h : LinearNoise X) :
    (L.law u).map (fun ω => (L.move u ω,X ω - u * covariance X L.Y freeSource)) =
      freeSource.map (fun ω => (ω,X ω)) := by
  let extract := fun z : Index → ℝ =>
    ((fun n => z (.inl n),fun n => z (.inr (.inl n))),z (.inr (.inr ())))
  have he : Measurable extract := by unfold extract; fun_prop
  have h₀ := congrArg (Measure.map extract) (family_shift (probe_meas hm) (probe_linear h)
    L.hm L.linear u)
  rw [Measure.map_map he (measurable_pi_lambda _ fun i => (probe_meas hm i).sub measurable_const),
    Measure.map_map he (measurable_pi_lambda _ (probe_meas hm))] at h₀
  exact h₀

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
