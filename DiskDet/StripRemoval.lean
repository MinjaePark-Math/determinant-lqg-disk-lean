import DiskDet.StripEdges

/-! Remove the same real continuous radial trajectory on each compact band.
The coefficient of the Jacobian is aQ/2 = 1 + a²/4. -/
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

theorem jac_eq {u : B} (h : regular u) : log (cosh (time u.val)) = jac u.val := by
  have hp := norm_pos_iff.mpr h.1
  have hm := norm_pos_iff.mpr h.2
  have he : ‖1 + u.val‖ ^ 2 + ‖1 - u.val‖ ^ 2 = 4 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub,
      norm_square,Complex.normSq_one]
    ring
  have ht : cosh (time u.val) = 2 / ‖1+u.val‖ / ‖1-u.val‖ := by
    rw [cosh_eq,time,neg_sub,exp_sub,exp_sub,exp_log hp,exp_log hm]
    field_simp
    nlinarith
  rw [ht,log_div (by positivity) hm.ne',log_div (by norm_num) hp.ne']
  rfl

def multiplier (k : ℕ) (b : ℝ) (R : Flow) : C(ℝ × B, ℝ≥0) where
  toFun z := (exp (-(z.1/2) * (b + R (stopped k z.2)) +
    (1+z.1^2/4)*log (cosh (stopped k z.2)))).toNNReal
  continuous_toFun := by
    have hs := (stopped_cont k).comp (continuous_snd (X := ℝ))
    have hh := (Real.continuous_cosh.comp hs).log (fun _ => (cosh_pos _).ne')
    exact continuous_real_toNNReal.comp (Real.continuous_exp.comp
      (((continuous_fst.div_const 2).neg.mul (continuous_const.add
        (R.continuous.comp hs))).add ((continuous_const.add
          ((continuous_fst.pow 2).div_const 4)).mul hh)))

def tilt (k : ℕ) (b : ℝ) (R : Flow) (a : ℝ) : B →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfCompact ((multiplier k b R).curry a)

theorem tilt_pos (k : ℕ) (b : ℝ) (R : Flow) (a : ℝ) (u : B) : 0 < tilt k b R a u :=
  toNNReal_pos.mpr (exp_pos _)

theorem tilt_limit {c : ℕ → ℝ} (ht : Tendsto c atTop (𝓝 2)) (k : ℕ) (b : ℝ) (R : Flow) :
    Tendsto (fun n => tilt k b R (c n)) atTop (𝓝 (tilt k b R 2)) :=
  BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp
      (((multiplier k b R).curry.continuous.tendsto _).comp ht))

def remove (k : ℕ) (A : SmoothBasis) (R : FreeSample → Flow) (a : ℝ)
    (μ : FreeSample → FiniteMeasure UniformEmbedding.Boundary) (x : FreeSample) :=
  weighted (band k (μ x)) (tilt k (fullMean A 0 1 x) (R x) a)

def sub {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2) (x : FreeSample) :=
  criticalScale a • lengthLimit ha x

theorem removed_limit (A : SmoothBasis) (R : FreeSample → Flow)
    {c : ℕ → ℝ} (hc : ∀ n, c n ∈ Ioo (0:ℝ) 2) (ht : Tendsto c atTop (𝓝 2)) (k : ℕ) :
    InProbability freeSource (fun n => remove k A R (c n) (sub (hc n)))
      (remove k A R 2 criticalLength) := by
  intro u hu
  obtain ⟨v,hv,hw⟩ := free_bands hc ht k u hu
  refine ⟨v,hv,?_⟩
  filter_upwards [hw] with x hx
  exact weighted_limit hx ((tilt_limit ht k (fullMean A 0 1 x) (R x)).comp
    (hu.comp hv).tendsto_atTop)

end Fixed
end Radius
end DiskDet.TripleAction.Strip
