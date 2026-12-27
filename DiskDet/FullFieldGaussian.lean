import DiskDet.CenteredField
import DiskDet.GaussianBasisLaw

/-!
# Gaussian projections of the two-precision series

A bounded linear functional of the reconstructed infinite series is Gaussian.
The cutoff changes the vectors in the series, so this applies even though the
finite-cutoff law retains an infinite tail at the source precision.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Topology NNReal
namespace DiskDet.FullField
open Readout SequenceLaw
noncomputable section

local notation "Pstd" => Loops.coordinateLaw 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 500000 in
/-- The projection has variance given by the sum of the squared projected modes. -/
theorem projected_standard (v : ℕ → E) (hv : Summable fun j => ‖v j‖ ^ 2)
    (χ : E →L[ℝ] ℝ) :
    ((Pstd).map (field id v)).map χ =
      gaussianReal 0 ⟨∑' j, χ (v j) ^ 2, tsum_nonneg fun _ => sq_nonneg _⟩ := by
  letI : IsProbabilityMeasure (Pstd) := by unfold Loops.coordinateLaw; infer_instance
  have hsum : Summable (fun j => χ (v j) ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hv.mul_left (‖χ‖ ^ 2))
    intro j
    rw [← mul_pow, sq_le_sq, ← Real.norm_eq_abs]
    exact (χ.le_opNorm (v j)).trans (le_abs_self _)
  apply Measure.ext_of_charFun
  funext t
  let Test := BoundedContinuousFunction.innerProbChar t
  have hlim : Tendsto
      (fun n => ∫ x, Test (χ (partialSum v n x)) ∂Pstd) atTop
      (𝓝 (charFun (((Pstd).map (field id v)).map χ) t)) := by
    rw [charFun_eq_integral_innerProbChar, integral_map χ.continuous.measurable.aemeasurable
        Test.continuous.aestronglyMeasurable,
      integral_map (measurable_field id v).aemeasurable
        (show Continuous (fun x => Test (χ x)) from Test.continuous.comp χ.continuous).aestronglyMeasurable]
    apply tendsto_integral_filter_of_norm_le_const
    · refine Eventually.of_forall fun n => ?_
      have hc : Continuous (partialSum v n) := by unfold partialSum; fun_prop
      exact (Test.continuous.comp (χ.continuous.comp hc)).aestronglyMeasurable
    · exact ⟨‖Test‖, Eventually.of_forall fun n =>
        ae_of_all _ fun x => Test.norm_coe_le_norm _⟩
    · filter_upwards [Quenched.gaussian_partial_ae v hv] with x hx
      have ht : Tendsto (fun n => partialSum v n x) atTop (𝓝 (field id v x)) := by
        rw [show field id v x = _ from hx.limUnder_eq]
        exact hx
      exact (Test.continuous.comp χ.continuous).continuousAt.tendsto.comp ht
  have heq (n : ℕ) :
      (∫ x, Test (χ (partialSum v n x)) ∂Pstd) =
        Complex.exp (-((∑ j ∈ Finset.range n, χ (v j) ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
    have hchar := GaussianBasisLaw.partial_char n (fun j => χ (v j)) t
    simpa only [Test, BoundedContinuousFunction.innerProbChar_apply, partialSum, map_sum, map_smul,
      RCLike.inner_apply, conj_trivial, mul_pow, ← Finset.mul_sum, Complex.ofReal_mul,
      Complex.ofReal_pow, neg_mul, mul_comm ((t : ℂ) ^ 2)] using hchar
  simp_rw [heq] at hlim
  apply tendsto_nhds_unique hlim
  have hcont : Continuous (fun r : ℝ => Complex.exp (-(r : ℂ) * (t : ℂ) ^ 2 / 2)) := by fun_prop
  rw [charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, neg_div, neg_mul]
  simpa only [Function.comp_def, neg_mul, neg_div] using hcont.continuousAt.tendsto.comp hsum.hasSum.tendsto_sum_nat

/-- At a fixed cutoff every real continuous linear projection is centered Gaussian. -/
theorem mixed_gaussian (v : ℕ → E) (hv : Summable fun j => ‖v j‖ ^ 2)
    (n : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (χ : E →L[ℝ] ℝ) :
    ∃ r : ℝ≥0, ((mixed n p q).map (field id v)).map χ = gaussianReal 0 r := by
  let a := 1/p
  let b := 1/q
  let w (j : ℕ) := (if j < n then b else a) • v j
  have hw : Summable (fun j => ‖w j‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _
      (hv.mul_left (max (‖a‖ ^ 2) (‖b‖ ^ 2)))
    intro j
    dsimp only [w]
    rw [norm_smul, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hpartial (m : ℕ) (x : ℕ → ℝ) :
      partialSum v m (splice a b n x) = partialSum w m x := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j < n <;> simp only [splice, w, hj, if_true, if_false, ← mul_smul, mul_comm]
  have hf : (field id v) ∘ (splice a b n) = field id w := by
    funext x
    simp only [Function.comp_apply, field, hpartial]
  rw [← weighted_sequence hp hq, weighted_splice_law _ hp hq, TwoCharge.standard_source,
    Measure.map_map (measurable_field id v) (TwoCharge.measurable_head_scale _ _ _), hf]
  exact ⟨_, projected_standard w hw χ⟩

end
end DiskDet.FullField
