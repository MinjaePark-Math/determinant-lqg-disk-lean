import DiskDet.StripRebuildLength

/-! Reassemble the field for any radial path in the original chart. -/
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


open FunctionField HarmonicMass

def chartMap (a : ℝ) : C(Motion × ↥Sobolev.D,ℝ) where
  toFun z := z.1 (time z.2.val) + boundaryCharge a * jac z.2.val
  continuous_toFun := (continuous_fst.eval (clock_cont.comp continuous_snd)).add
    (continuous_const.mul (jac_cont.comp continuous_snd))

def height (a : ℝ) (g : Motion) := toLocal ((chartMap a).curry g)

def field (a : ℝ) (x : Data × Motion) := x.1.1 + height a x.2

theorem field_meas (a : ℝ) : Measurable (field a) :=
  measurable_fst.fst.add ((toLocal_cont.comp (chartMap a).curry.continuous).measurable.comp
    measurable_snd)

theorem height_read (a : ℝ) (g : Motion) (f : Test) :
    localRead f (height a g) = ∫ z in Sobolev.D,
      (g (time z) + boundaryCharge a * jac z) * f.val z := by
  rw [height,toLocal_read]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  dsimp only
  rw [zeroExtend,dif_pos hz]
  rfl

theorem absolute_read (a : ℝ) (z : Ω × ℝ) (f : Test) :
    localRead f (height a (absolutePath A (drift a) z)) =
      (∫ w in Sobolev.D, path A z.1 (time w) * f.val w) +
        z.2 * readTest f oneImage + localRead f (shift a) := by
  have h₁ := Direction.trace_integrable (path A z.1) f
  have h₂ := (Sobolev.Chart.test_integrable (continuousOn_const (c := (1:ℝ))) f).const_mul z.2
  have h₃ : ContinuousOn (fun w => boundaryCharge a * jac w - drift a * |time w|) Sobolev.D :=
    continuousOn_iff_continuous_restrict.mpr
      ((continuous_const.mul jac_cont).sub (continuous_const.mul clock_cont.abs))
  have hi : IntegrableOn (fun w => path A z.1 (time w) * f.val w + z.2 * (1 * f.val w))
      Sobolev.D := h₁.add h₂
  rw [height_read,oneImage,read_plane,← integral_const_mul,← integral_add h₁ h₂]
  have he : localRead f (shift a) = ∫ w in Sobolev.D,
      (boundaryCharge a * jac w - drift a * |time w|) * f.val w := by
    rw [shift,toLocal_read]
    apply setIntegral_congr_fun measurableSet_ball
    intro w hw
    dsimp only
    rw [zeroExtend,dif_pos hw]
    rfl
  rw [he,← integral_add hi (Sobolev.Chart.test_integrable h₃ f)]
  apply setIntegral_congr_fun measurableSet_ball
  intro w _
  simp only [absolutePath,Grid.realize,ContinuousMap.coe_mk]
  ring

theorem field_free (ha : a ∈ Ioo (0:ℝ) 2) (z : Ω × ℝ) :
    field a (lateral A ha z.1,absolutePath A (drift a) z) = freeStrip A a z := by
  apply dual_ext
  intro f
  change localRead f ((projection A).Y z.1 + height a (absolutePath A (drift a) z)) = _
  rw [map_add,Projection.Y_read,absolute_read,freeStrip,map_add,localRead_code,map_add,
    map_smul,smul_eq_mul]
  change readTest f (Upper.pinField A z.1) - (∫ w in Sobolev.D, path A z.1 (time w) * f.val w) +
    _ = _
  ring

end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
