import DiskDet.StripMovingProbe

/-! The harmonic component transforms by pullback followed by one random scalar subtraction. -/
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

namespace Moving

open HarmonicMass
local notation "Pstd" => Loops.coordinateLaw 1
variable (c : Sobolev.Chart)

open scoped InnerProductSpace

local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local notation "H" => Lp ℝ 2 Pstd
local notation "G" => Lp ℝ 2 freeSource
variable (hr : 0 < r) (hs : 0 < s)

theorem second : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
  measurePreserving_snd

def liftSecond : H →ₗᵢ[ℝ] G := Lp.compMeasurePreservingₗᵢ ℝ _ second

def liftHarmonic : H →ₗᵢ[ℝ] G := Lp.compMeasurePreservingₗᵢ ℝ _ (second.comp (preserving A c))

def scalarVector := liftSecond (pointL2 (c.act 0))

theorem scalar_ae : ⇑(scalarVector c) =ᵐ[freeSource] fun ω => c.scalar ω.2 := by
  have hz : (0:ℂ) ∈ Sobolev.D := by simp [Sobolev.D]
  have h := field_ae_pointL2 (mem_ball_zero_iff.mp (c.interior hz))
  filter_upwards [Lp.coeFn_compMeasurePreserving (pointL2 (c.act 0)) second,
    second.quasiMeasurePreserving.ae c.scalar_ae,second.quasiMeasurePreserving.ae h]
      with ω hx he hp
  exact hx.trans (he.trans hp).symm

theorem path_transform : ∀ᵐ ω ∂freeSource, ∀ z : ↥Sobolev.D,
    HarmonicMass.field (move A c ω).2 z.val =
      HarmonicMass.field ω.2 (c.act z.val) - c.scalar ω.2 := by
  filter_upwards [move_ae A c,(second.comp (preserving A c)).quasiMeasurePreserving.ae
      harmonic_path_ae,second.quasiMeasurePreserving.ae (c.corrected_path 0)] with ω h he hp z
  have hv := pointValue_eq hp.1 hp.2.1 z
  rw [Sobolev.Chart.corrected,zero_smul,add_zero,Sobolev.Chart.transformed,zero_mul,add_zero] at hv
  exact (congrFun he z).symm.trans ((congrArg (pointValue z) h.2).trans hv)

theorem point_transform (z : ↥Sobolev.D) :
    liftHarmonic A c (pointL2 z.val) =
      liftSecond (pointL2 (c.act z.val)) - scalarVector c := by
  have hl := field_ae_pointL2 (mem_ball_zero_iff.mp z.property)
  have hr' := field_ae_pointL2 (mem_ball_zero_iff.mp (c.interior z.property))
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (pointL2 z.val) (second.comp (preserving A c)),
    Lp.coeFn_compMeasurePreserving (pointL2 (c.act z.val)) second,
    Lp.coeFn_sub (liftSecond (pointL2 (c.act z.val))) (scalarVector c),
    (second.comp (preserving A c)).quasiMeasurePreserving.ae hl,
    second.quasiMeasurePreserving.ae hr',scalar_ae c,path_transform A c]
    with ω h₁ h₂ h₃ h₄ h₅ h₆ h₇
  refine (h₁.trans h₄.symm).trans ((h₇ z).trans ?_)
  exact (congrArg₂ (fun x y : ℝ => x-y) (h₅.trans h₂.symm) h₆.symm).trans h₃.symm

include hs in
theorem arc_transform {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    liftHarmonic A (zoom 0 hr) (arcVector 0 s θ) =
      liftSecond (arcVector 0 (r*s) θ) - scalarVector (zoom 0 hr) := by
  have h := point_transform A (zoom 0 hr)
    ⟨_,mem_ball_zero_iff.mpr (chart_lt (arch_pos 0 hs hθ))⟩
  simpa only [dilate_arc hr hs hθ] using h

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
