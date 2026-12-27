import DiskDet.SemicircleShift

/-! # Wick translation of an arbitrary family of Gaussian observations -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped InnerProductSpace ENNReal NNReal
noncomputable section
namespace DiskDet.Semicircle
open HalfPlane
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 110000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

variable {I : Type} {U : I → H} {Z : H}


theorem observations_translate_all (hu : ∀ i, U i ∈ gaussianSpace)
    (hz : Z ∈ gaussianSpace) (a : ℝ) :
    ((Pstd).withDensity (fun ω => ENNReal.ofReal (wickValue a Z ω))).map
      (fun ω => observations U ω - (a/2) • response U Z) = (Pstd).map (observations U) := by
  have hf : Measurable (fun ω => observations U ω - (a/2) • response U Z) :=
    measurable_pi_lambda _ fun i => (Lp.stronglyMeasurable (U i)).measurable.sub measurable_const
  let M : ∀ J : Finset I, Measure (J → ℝ) :=
    fun J => ((Pstd).map (observations U)).map (J.restrict (π := fun _ => ℝ))
  letI (J : Finset I) : IsFiniteMeasure (M J) := by unfold M; infer_instance
  apply IsProjectiveLimit.unique (P := M) _ (fun _ => rfl)
  intro J
  have hm : Measurable (J.restrict (π := fun _ => ℝ)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  unfold M
  rw [Measure.map_map hm hf,Measure.map_map hm (observations_meas U)]
  exact observations_translate (U := fun i : J => U i) (fun i => hu i) hz a

theorem wickValue_meas (a : ℝ) (Z : H) : Measurable (wickValue a Z) :=
  ((measurable_const.mul (Lp.stronglyMeasurable Z).measurable).sub measurable_const).exp

theorem observations_insert (hu : ∀ i, U i ∈ gaussianSpace) (hz : Z ∈ gaussianSpace)
    (a : ℝ) {F : (I → ℝ) → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ ω, ENNReal.ofReal (wickValue a Z ω) * F (observations U ω) ∂Pstd) =
      ∫⁻ ω, F (observations U ω + (a/2) • response U Z) ∂Pstd := by
  let d := (a/2) • response U Z
  have hd : Measurable (fun f : I → ℝ => f + d) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i).add measurable_const
  have hm : Measurable (fun ω => observations U ω - d) :=
    measurable_pi_lambda _ fun i => (Lp.stronglyMeasurable (U i)).measurable.sub measurable_const
  have he := congrArg (fun μ : Measure (I → ℝ) => ∫⁻ u, (F ∘ (fun f => f + d)) u ∂μ)
    (observations_translate_all hu hz a)
  dsimp only at he
  rw [lintegral_map (hf.comp hd) hm,lintegral_map (hf.comp hd) (observations_meas U)] at he
  simp only [Function.comp_apply,sub_add_cancel,d] at he
  rw [lintegral_withDensity_eq_lintegral_mul _ (wickValue_meas _ _).ennreal_ofReal
    (show Measurable (fun ω => F (observations U ω)) from hf.comp (observations_meas U))] at he
  exact he

theorem observations_two {Y : H} (hu : ∀ i, U i ∈ gaussianSpace)
    (hy : Y ∈ gaussianSpace) (hz : Z ∈ gaussianSpace)
    (a : ℝ) {F : (I → ℝ) → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ ω, ENNReal.ofReal (wickValue a Y ω * wickValue a Z ω) * F (observations U ω) ∂Pstd) =
      ENNReal.ofReal (Real.exp (a^2/4 * ⟪Y,Z⟫_ℝ)) *
        ∫⁻ ω, F (observations U ω + (a/2) • response U (Y+Z)) ∂Pstd := by
  rw [← observations_insert hu (gaussianSpace.add_mem hy hz) a hf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [wick_product a Y Z] with ω h
  rw [h,ENNReal.ofReal_mul (show 0 ≤ wickValue a (Y+Z) ω from (Real.exp_pos _).le),
    mul_comm (ENNReal.ofReal (wickValue a (Y+Z) ω)),mul_assoc]

end DiskDet.Semicircle
end
