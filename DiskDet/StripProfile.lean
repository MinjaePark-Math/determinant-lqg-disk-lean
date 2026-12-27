import DiskDet.StripCoordinates

/-! The strip field in a fixed disk embedding. A continuous path gives
the radial component of the field. The lateral distribution is fixed
while changing the boundary charge. -/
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

open FunctionField
abbrev Trajectory := C(ℝ,Point)

instance trajectorySpace : MeasurableSpace Trajectory := borel _
instance trajectoryBorel : BorelSpace Trajectory := ⟨rfl⟩

def radialValue (d : ℝ) (w : Trajectory) (s : ℝ) : ℝ :=
  - size (translate (d * |s|) (w s))

theorem radial_cont : Continuous (fun z : (ℝ × Trajectory) × ℝ =>
    radialValue z.1.1 z.1.2 z.2) := by
  have he : Continuous (fun z : (ℝ × Trajectory) × ℝ => z.1.2 z.2) :=
    continuous_fst.snd.eval continuous_snd
  have hs : Continuous size := by unfold size; fun_prop
  exact (hs.comp ((he.fst.add (continuous_fst.fst.mul continuous_snd.abs)).prodMk he.snd)).neg

def profileMap : C(((ℝ × ℝ) × Trajectory) × (↥Sobolev.D),ℝ) where
  toFun z := radialValue z.1.1.1 z.1.2 (time z.2.val) + z.1.1.2 * jac z.2.val
  continuous_toFun := by
    exact (radial_cont.comp ((continuous_fst.fst.fst.prodMk continuous_fst.snd).prodMk
      (clock_cont.comp continuous_snd))).add
        (continuous_fst.fst.snd.mul (jac_cont.comp continuous_snd))

def addition (x : (ℝ × ℝ) × Trajectory) := toLocal (profileMap.curry x)

theorem addition_cont : Continuous addition :=
  toLocal_cont.comp profileMap.curry.continuous

def body (a : ℝ) (w : Trajectory) : LocalDual :=
  addition ((drift a,boundaryCharge a),w)

theorem body_limit {c : ℕ → ℝ} (ht : Tendsto c atTop (𝓝 2)) (w : Trajectory) :
    Tendsto (fun n => body (c n) w) atTop (𝓝 (body 2 w)) := by
  have hq : Tendsto (fun n => boundaryCharge (c n)) atTop (𝓝 (boundaryCharge 2)) :=
    (tendsto_const_nhds.div ht (by norm_num)).add (ht.div_const _)
  have hd : Tendsto (fun n => drift (c n)) atTop (𝓝 (drift 2)) := by
    rw [drift_zero]
    exact drift_limit ht
  exact (addition_cont.tendsto _).comp ((hd.prodMk_nhds hq).prodMk_nhds tendsto_const_nhds)

theorem body_test (a : ℝ) (w : Trajectory) (t : Test) :
    localRead t (body a w) = ∫ z in Sobolev.D,
      (radialValue (drift a) w (time z) + boundaryCharge a * jac z) * t.val z := by
  rw [body,addition,toLocal_read]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  dsimp only
  rw [zeroExtend,dif_pos hz]
  rfl

variable {S T : Type} [MeasurableSpace S] [MeasurableSpace T]

def original (Y : S → LocalDual) (W : T → Trajectory) (a : ℝ) (x : S × T) :=
  Y x.1 + body a (W x.2)

theorem original_meas {Y : S → LocalDual} {W : T → Trajectory}
    (hy : Measurable Y) (hw : Measurable W) (a : ℝ) : Measurable (original Y W a) :=
  (hy.comp measurable_fst).add
    (addition_cont.measurable.comp (measurable_const.prodMk (hw.comp measurable_snd)))

theorem field_limit (Y : S → LocalDual) (W : T → Trajectory) (P : Measure (S × T))
    {c : ℕ → ℝ} (ht : Tendsto c atTop (𝓝 2)) :
    InProbability P (fun n => original Y W (c n)) (original Y W 2) := by
  intro u hu
  exact ⟨id,strictMono_id,ae_of_all _ fun x =>
    tendsto_const_nhds.add ((body_limit ht (W x.2)).comp hu.tendsto_atTop)⟩

end Radius
end DiskDet.TripleAction.Strip
