import DiskDet.StripGridConvergence

/-! Shifting to any specified candidate time cancels its exponential weight. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)


local notation "Ω" => FreeSample
variable {a r : ℝ}

namespace Contest
variable {H : ℝ → ℝ} {i j : ℤ} {n : ℕ} {T R : ℝ}


def origin (a : ℝ) (ω : Ω) : Motion := ⟨height A a ω,height_cont A a ω⟩

theorem origin_meas (a : ℝ) : Measurable (origin A a) :=
  eval_embed.measurable_comp_iff.mp (measurable_pi_lambda _ fun i => height_meas A a (i:ℝ))

def sink (a : ℝ) (f : Motion) : Motion where
  toFun t := level a f t
  continuous_toFun := f.continuous.sub (continuous_const.mul continuous_abs)

theorem sink_meas (a : ℝ) : Measurable (sink a) :=
  eval_embed.measurable_comp_iff.mp (measurable_pi_lambda _ fun i =>
    (continuous_eval_const (i:ℝ)).measurable.sub measurable_const)

theorem view_law (a b : ℝ) :
    (changeNoise (radial A b - radial A 0) (drift a)).map
      (fun ω => viewAt a (path A ω) b) = freeSource.map (origin A a) := by
  have he : (fun ω => viewAt a (path A ω) b) = sink a ∘ recut b ∘ moved A 0 b (drift a) := by
    funext ω
    apply ContinuousMap.ext
    intro t
    simp only [viewAt,level,Function.comp_apply,sink,recut,moved,ramp,
      ContinuousMap.coe_mk,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,
      abs_zero,sub_zero,sub_self,add_sub_cancel_right]
    ring
  rw [he,← Measure.map_map (sink_meas a) ((recut_meas b).comp (moved_meas A _ _ _)),
      ← Measure.map_map (recut_meas b) (moved_meas A _ _ _),moved_law,
      Measure.map_map (recut_meas b) (path_meas A),recut_law,
      Measure.map_map (sink_meas a) (path_meas A)]
  rfl

def localMass (a : ℝ) (n : ℕ) (F : Motion → ℝ≥0∞) :=
  ∫⁻ ω, (record n).indicator F (origin A a ω) ∂freeSource

theorem term_integral (a b : ℝ) (n : ℕ) {F : Motion → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ ω, term a n F b (path A ω) ∂freeSource) = localMass A a n F := by
  let J := (record n).indicator F
  have hj : Measurable J := hf.indicator (record_meas n)
  have hd : Measurable (HalfPlane.tilt (drift a) (2*|b|) ∘ radial A b) :=
    ((measurable_const.mul (radial_meas A b)).sub measurable_const).exp.ennreal_ofReal
  have hh : Measurable (fun ω => viewAt a (path A ω) b) := (view_meas a b).comp (path_meas A)
  have hu : Measurable (fun ω => J (viewAt a (path A ω) b)) := hj.comp hh
  rw [localMass,← lintegral_map hj (origin_meas A a),← view_law A a b,lintegral_map hj hh,
    changeNoise,increment_variance,sub_zero,show radial A 0 = 0 from sub_self _,sub_zero,
    lintegral_withDensity_eq_lintegral_mul _ hd hu]
  apply lintegral_congr_ae
  filter_upwards [modification A b] with ω h
  change path A ω b = _ at h
  change ENNReal.ofReal (exp (drift a * level a (path A ω) b)) * J _ =
    HalfPlane.tilt (drift a) (2*|b|) (radial A b ω) * J _
  rw [level,h,HalfPlane.tilt]
  congr 3
  ring

theorem total_eq (a : ℝ) (n : ℕ) {F : Motion → ℝ≥0∞} (hf : Measurable F) :
    total A a n F = (places n).card * localMass A a n F := by
  rw [total]
  simp only [tally]
  rw [lintegral_finset_sum _ (fun i _ => show Measurable
    (fun ω => term a n F (tick n i) (path A ω)) from (term_meas a n hf _).comp (path_meas A))]
  simp_rw [term_integral A _ _ _ hf]
  rw [Finset.sum_const,nsmul_eq_mul]

end Contest
end DiskDet.DiameterGreen.Grid
