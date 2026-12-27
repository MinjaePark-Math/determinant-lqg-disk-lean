import DiskDet.StripIdentified

/-! A single continuous change of the disk field away from the two strip ends. -/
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

def changeAt (a : ℝ) (ω : Ω) (g : Motion) (z : ℂ) :=
  g (time z) - path A ω (time z) - fullMean A 0 1 ω + boundaryCharge a * Radius.jac z

theorem change_cont (a : ℝ) (ω : Ω) (g : Motion) :
    Continuous (fun z : ↥Sobolev.D => changeAt A a ω g z.val) :=
  (((g.continuous.comp clock_cont).sub ((path A ω).continuous.comp clock_cont)).sub
    continuous_const).add (continuous_const.mul jac_cont)

def directField (a : ℝ) (ω : Ω) (g : Motion) :=
  localCode (diskSample A ω) + toLocal ⟨_,change_cont A a ω g⟩

theorem direct_eq (a : ℝ) (D : Source) (ω : Ω) (g : Motion) :
    directField A a ω g = field a (snapshot A a D ω,g) := by
  apply dual_ext
  intro f
  change localRead f (directField A a ω g) =
    localRead f ((projection A).Y ω + height a g)
  rw [directField,map_add,map_add,localRead_code,toLocal_read,Projection.Y_read,
    Upper.pinField,map_add,map_smul,smul_eq_mul,height_read]
  change _ = readTest f (diskSample A ω) + -fullMean A 0 1 ω * readTest f oneImage -
    (∫ z in Sobolev.D, path A ω (time z) * f.val z) +
    ∫ z in Sobolev.D, (g (time z) + boundaryCharge a * Radius.jac z) * f.val z
  have h₁ := Direction.trace_integrable (path A ω) f
  have h₂ := (Sobolev.Chart.test_integrable (continuousOn_const (c := (1:ℝ))) f).const_mul
    (-fullMean A 0 1 ω)
  have h₃ : ContinuousOn (fun w => g (time w) + boundaryCharge a * Radius.jac w) Sobolev.D :=
    continuousOn_iff_continuous_restrict.mpr
      ((g.continuous.comp clock_cont).add (continuous_const.mul jac_cont))
  have h₄ : IntegrableOn (fun z => -fullMean A 0 1 ω * (1 * f.val z) - path A ω (time z) * f.val z) Sobolev.D := h₂.sub h₁
  rw [oneImage,read_plane,← integral_const_mul,add_sub_assoc,← integral_sub h₂ h₁,
    add_assoc,← integral_add h₄ (Sobolev.Chart.test_integrable h₃ f)]
  congr 1
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  dsimp only
  rw [zeroExtend,dif_pos hz]
  change changeAt A a ω g z * f.val z = _
  unfold changeAt
  ring

def densityAt (a : ℝ) (ω : Ω) (g : Motion) (u : B) :=
  ENNReal.ofReal (exp (a/2 * changeAt A a ω g u.val))

def directLength (a : ℝ) (D : Source) (ω : Ω) (g : Motion) :=
  (((D.value ω).toMeasure.map rim.symm).withDensity
    (densityAt A a ω g)).restrict {u | regular u}

theorem density_eq (ha : 0 < a) (ω : Ω) (g : Motion) (k : ℕ) {u : B} (h : side k u) :
    ((projection A).multiplierAt a k ω u : ℝ≥0∞) * density a k (g,u) =
      densityAt A a ω g u := by
  change ENNReal.ofReal (exp (-(a/2)*(fullMean A 0 1 ω + path A ω (stopped k u)) +
    (1+a^2/4)*log (cosh (stopped k u)))) * _ = _
  have he : a/2 * boundaryCharge a = 1 + a^2/4 := by
    unfold boundaryCharge
    field_simp
    ring
  rw [density,densityAt,changeAt,← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_add,stopped_eq h,jac_eq (show regular u from ⟨h.1,h.2.1⟩),← he]
  congr 2
  ring

theorem piece_eq (ha : 0 < a) (D : Source) (ω : Ω) (g : Motion) (k : ℕ) :
    piece a k (snapshot A a D ω,g) =
      (((D.value ω).toMeasure.map rim.symm).withDensity (densityAt A a ω g)).restrict
        {u | side k u} := by
  let p := projection A
  have hf : Measurable (fun u => (p.multiplierAt a k ω u : ℝ≥0∞)) :=
    (tilt k (fullMean p.basis 0 1 ω) (p.path ω) a).continuous.measurable.coe_nnreal_ennreal
  have hg : Measurable (fun u => density a k (g,u)) :=
    (density_meas a k).comp (measurable_const.prodMk measurable_id)
  change ((p.lateral a D).part k ω).withDensity (fun u => density a k (g,u)) = _
  rw [p.all_pieces,← withDensity_mul _ hf hg]
  ext E he
  rw [withDensity_apply _ he,Measure.restrict_restrict he,Measure.restrict_apply he,
    withDensity_apply _ (he.inter (side_meas k))]
  exact lintegral_congr_ae ((ae_restrict_mem (he.inter (side_meas k))).mono
    fun _ hu => density_eq A ha ω g k hu.2)

theorem length_eq (ha : 0 < a) (D : Source) (ω : Ω) (g : Motion) :
    directLength A a D ω g = length a (snapshot A a D ω,g) := by
  rw [length,Measure.sum_congr (fun k => piece_eq A ha D ω g k),
    ← Measure.restrict_iUnion Projection.sides_disjoint side_meas,Projection.sides_cover]
  rfl

def direct (a : ℝ) (D : Source) (x : Ω × Motion) : Pair :=
  (directField A a x.1 x.2,clip (directLength A a D x.1 x.2))

theorem direct_map (ha : 0 < a) (D : Source) :
    direct A a D = output a ∘ Prod.map (snapshot A a D) id := by
  funext x
  exact Prod.ext (direct_eq A a D x.1 x.2) (congrArg clip (length_eq A ha D x.1 x.2))

theorem direct_meas (ha : 0 < a) (D : Source) : Measurable (direct A a D) := by
  rw [direct_map A ha D]
  exact (output_meas _).comp ((snapshot_meas A a D).prodMap measurable_id)

end Original
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
