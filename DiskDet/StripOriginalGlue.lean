import DiskDet.StripOriginalBands

/-! Uniqueness of the global boundary length from local chaos approximations off the two poles. -/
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
variable (A : SmoothBasis) {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

open FullField

namespace Reconstruct

namespace Original

open FunctionField HarmonicMass

local notation "FM" => FiniteMeasure BoundaryPoint

theorem local_unique {s : ℕ → Ω → FM} {x y : Ω → FM}
    (hx : InProbability freeSource s x) (hy : InProbability freeSource s y) :
    x =ᵐ[freeSource] y := by
  obtain ⟨u,hu,hu'⟩ := hx id strictMono_id
  obtain ⟨v,hv,hv'⟩ := hy u hu
  filter_upwards [hu',hv'] with ω a b
  exact tendsto_nhds_unique (a.comp hv.tendsto_atTop) b

def LocalChaos (s : ℕ → ℕ → Ω → FM) (μ : Ω → Measure B) : Prop :=
  (∀ᵐ ω ∂freeSource, μ ω {u | ¬regular u} = 0) ∧
  ∀ k, ∃ x : Ω → FM, InProbability freeSource (s k) x ∧
    ∀ᵐ ω ∂freeSource, (x ω).toMeasure = (μ ω).restrict {u | side k u}

theorem combine (μ : Measure B) (h : μ {u | ¬regular u} = 0) :
    Measure.sum (fun k => μ.restrict {u | side k u}) = μ := by
  rw [← Measure.restrict_iUnion Projection.sides_disjoint side_meas,Projection.sides_cover]
  exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr h)

theorem unique {s : ℕ → ℕ → Ω → FM} {μ ν : Ω → Measure B}
    (h : LocalChaos s μ) (k : LocalChaos s ν) : μ =ᵐ[freeSource] ν := by
  have he (i : ℕ) : ∀ᵐ ω ∂freeSource,
      (μ ω).restrict {u | side i u} = (ν ω).restrict {u | side i u} := by
    obtain ⟨x,hx,ex⟩ := h.2 i
    obtain ⟨y,hy,ey⟩ := k.2 i
    filter_upwards [local_unique hx hy,ex,ey] with ω e e₁ e₂
    rw [← e₁,← e₂,e]
  filter_upwards [ae_all_iff.mpr he,h.1,k.1] with ω hω hm hn
  exact (combine _ hm).symm.trans ((Measure.sum_congr hω).trans (combine _ hn))

theorem chaos_low (ha : a ∈ Ioo (0:ℝ) 2) {v : ℕ → ℝ} (hv : ∀ n, 0 < v n)
    (ht : Tendsto v atTop (𝓝[>] 0)) (g : Motion) :
    LocalChaos (fun k n ω => changed A a (arcLength A a (v n) ω) ω g k)
      (fun ω => unscaled A a (lengthLimit ha ω) ω g) := by
  refine ⟨ae_of_all _ (fun ω => ?_),fun k => ⟨_,local_subcritical A ha hv ht g k,
    ae_of_all _ (fun ω => changed_eq A ha.1 _ ω g k)⟩⟩
  change unscaled A a (lengthLimit ha ω) ω g {u | ¬regular u} = 0
  rw [unscaled,Measure.restrict_apply ends_finite.measurableSet]
  have he : {u : B | ¬regular u} ∩ {u | regular u} = ∅ := by ext; simp
  rw [he,measure_empty]

theorem chaos_high {c : ℕ → ℝ} (hc : ∀ n, c n ∈ Ioo (0:ℝ) 2)
    (ht : Tendsto c atTop (𝓝 2)) (g : Motion) :
    LocalChaos (fun k n ω => changed A (c n) ((low (hc n)).value ω) ω g k)
      (fun ω => directLength A 2 high ω g) :=
  ⟨ae_of_all _ (fun ω => poles_zero A 2 high ω g),
    fun k => ⟨_,local_critical A hc ht g k,ae_of_all _ (fun ω =>
      changed_eq A (by norm_num : (0:ℝ) < 2) _ ω g k)⟩⟩

end Original
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
