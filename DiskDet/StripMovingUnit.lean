import DiskDet.StripMovingFresh
import DiskDet.StripMovingCancel

/-! Normalization commutes with horizontal transport and eliminates vertical translations. -/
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

open Metric
local notation "U" => UniformEmbedding.Boundary
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable (ha : a ∈ Ioo (0:ℝ) 2)
local notation "V" => (ℕ → ℝ)
local notation "Record" => ((ℕ → ℝ) × Measure U)
open RadialPairMoment

local notation "Cht" => NearCritical.Chart
open Rechart

def normalized (a : ℝ) (x : Pair) := unit a (record x)

theorem normalized_noAtoms {x : Pair} (hn : finite x.2 ≠ 0)
    (hd : NoAtoms (finite x.2).toMeasure) :
    NoAtoms (normalized a x).2.toMeasure := by
  change NoAtoms (finite x.2).normalize.toMeasure
  rw [normalized_eval _ hn]
  exact ⟨fun z => Measure.smul_absolutelyContinuous (measure_singleton z)⟩

theorem shift_unit (ν : Perimeter) (h : finite ν ≠ 0) (g t : Triple) :
    (finite (push g t ν)).normalize =
      (finite (push g t (asPerimeter (finite ν).normalize))).normalize := by
  let m := (finite ν).mass
  have hm : 0 < m := pos_iff_ne_zero.mpr ((finite ν).mass_nonzero_iff.mpr h)
  have he : ν = dilate m (asPerimeter (finite ν).normalize) :=
    (finite ν).self_eq_mass_smul_normalize
  conv_lhs => rw [he,push_dilate]
  change (m • finite (push g t (asPerimeter (finite ν).normalize))).normalize = _
  conv_lhs => rw [← unit_push]
  exact scaled_unit _ hm

theorem normalized_move (h : 0 < a) (t g : Triple) (x : Pair) (hn : finite x.2 ≠ 0) :
    normalized a (pull g t x.1 + boundaryCharge a • localCode (logField t g),push g t x.2) =
      change a t g (normalized a x) := by
  have hq := (charge_positive h).ne'
  apply Prod.ext
  · simp only [normalized,unit,record,push_mass,change,applyChart,params,weyl,
      map_smul,smul_add,smul_smul,one_div,mul_inv_cancel₀ hq,one_smul,map_sub,pull_one]
    abel
  · exact shift_unit x.2 hn g t

theorem normalized_vertical (h : 0 < a) (d : ℝ) (x : Pair) (hn : finite x.2 ≠ 0) :
    normalized a (verticalDisk a d x) = normalized a x := by
  let k := (exp (a/2*d)).toNNReal
  let m := (finite x.2).mass
  have hm : 0 < m := pos_iff_ne_zero.mpr ((finite x.2).mass_nonzero_iff.mpr hn)
  have hk : 0 < k := toNNReal_pos.mpr (exp_pos _)
  have he : finite (verticalDisk a d x).2 =
      (k*m) • (finite x.2).normalize.toFiniteMeasure := by
    rw [mul_smul,show m • (finite x.2).normalize.toFiniteMeasure = finite x.2 from
      (finite x.2).self_eq_mass_smul_normalize.symm]
    rfl
  apply Prod.ext
  · change x.1 + d • localCode oneImage -
      (2/a * log ((finite (verticalDisk a d x).2).mass:ℝ)) • localCode oneImage =
      x.1 - (2/a * log (m:ℝ)) • localCode oneImage
    have hv : (k:ℝ) = exp (a/2*d) := Real.coe_toNNReal _ (exp_pos _).le
    rw [he,scaled_mass,NNReal.coe_mul,hv,log_mul (exp_pos _).ne' (NNReal.coe_pos.mpr hm).ne',
      log_exp,show 2/a * (a/2*d + log (m:ℝ)) = d + 2/a * log (m:ℝ) by rw [mul_add]; field_simp,
      add_smul]
    abel
  · change (finite (verticalDisk a d x).2).normalize = _
    rw [he,scaled_unit _ (mul_pos hk hm)]
    rfl

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
