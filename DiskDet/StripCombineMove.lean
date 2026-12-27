import DiskDet.StripTiltTransport

/-! A common invariant of each basic transport is fixed by every finite linear combination. -/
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
variable {W : Type*} 

namespace Fixed
open Semicircle Real DiameterGreen DiameterGreen.Grid DiameterGreen.Sampling
variable {A : SmoothBasis} {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

namespace Direction
variable (L : Direction A)

theorem same_ae (u : ℝ) : ae (L.law u) = ae freeSource := by
  have hm : Measurable (HalfPlane.tilt u (variance L.Y freeSource) ∘ L.Y) :=
    ((measurable_const.mul L.hm).sub measurable_const).exp.ennreal_ofReal
  exact le_antisymm (L.ac u).ae_le (withDensity_absolutelyContinuous' hm.aemeasurable
    (ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')).ae_le

variable {ι : Type*}

def partialMove (D : ι → Direction A) (c : ι → ℝ) (S : Finset ι) (u : ℝ) (ω : Ω) : Ω :=
  (fun n => ω.1 n - u * ∑ i ∈ S, c i * covariance (fun z : Ω => z.1 n) (D i).Y freeSource,
   fun n => ω.2 n - u * ∑ i ∈ S, c i * covariance (fun z : Ω => z.2 n) (D i).Y freeSource)

theorem partial_fixed (D : ι → Direction A) (c : ι → ℝ) {F : Ω → W}
    (h : ∀ i u, ∀ᵐ ω ∂(D i).law u, F ((D i).move u ω) = F ω) (S : Finset ι) (u : ℝ) :
    ∀ᵐ ω ∂freeSource, F (partialMove D c S u ω) = F ω := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [partialMove]
  | @insert i S hi ih =>
    have he (ω : Ω) :
        partialMove D c (insert i S) u ω = partialMove D c S u ((D i).move (u*c i) ω) := by
      apply Prod.ext <;> funext n <;> simp only [partialMove,move,Finset.sum_insert hi] <;> ring
    rw [← (D i).same_ae (u*c i)]
    filter_upwards [h i (u*c i),((D i).move_preserving (u*c i)).quasiMeasurePreserving.ae ih]
      with ω hω hs
    rw [he,hs,hω]

theorem combo_fixed [Fintype ι] (D : ι → Direction A) (c : ι → ℝ) {F : Ω → W}
    (h : ∀ i u, ∀ᵐ ω ∂(D i).law u, F ((D i).move u ω) = F ω) (u : ℝ) :
    ∀ᵐ ω ∂(combo D c).law u, F ((combo D c).move u ω) = F ω := by
  have hc {X : Ω → ℝ} (hx : LinearNoise X) :
      covariance X (combo D c).Y freeSource = ∑ i, c i * covariance X (D i).Y freeSource := by
    rw [covariance_comm,combo,covariance_sum_left (fun i => (D i).linear.mem.const_smul (c i)) hx.mem]
    exact Finset.sum_congr rfl fun i _ => by rw [covariance_smul_left,covariance_comm]
  have he : (combo D c).move u = partialMove D c Finset.univ u := by
    funext ω
    apply Prod.ext <;> funext n
    · exact congrArg (fun v => ω.1 n - u * v) (hc (probe_linear (combo D c).linear (.inl n)))
    · exact congrArg (fun v => ω.2 n - u * v) (hc (probe_linear (combo D c).linear (.inr (.inl n))))
  rw [same_ae,he]
  exact partial_fixed D c h _ u

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
