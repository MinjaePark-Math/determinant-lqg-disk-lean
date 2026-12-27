import DiskDet.FreeField
import DiskDet.FullFieldGaussian

/-! # Characteristic function of the centered disk field

Projection to one real coordinate gives the characteristic function for each
series. The centered law is their convolution. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace DiskDet.Sobolev.Neumann

open TwoCharge SequenceLaw

noncomputable section

theorem block_char (v : ℕ → H0) (hv : Summable fun j => ‖v j‖ ^ 2) (t : H0) :
    charFun (block v (source 1)).toMeasure t =
      Complex.exp (-(↑(∑' j, ⟪v j,t⟫_ℝ ^ 2) : ℂ) / 2) := by
  change charFun ((source 1).map (Readout.field id v)) t = _
  rw [standard_source, charFun_eq_charFunDual_toDualMap, charFunDual_eq_charFun_map_one,
    FullField.projected_standard v hv, charFun_gaussianReal]
  simp [toDualMap_apply, real_inner_comm t, neg_div]

/-- At unit precision the characteristic exponent combines the projected
squared norms from the bulk and harmonic modes. -/
theorem centered_char (B : SmoothBasis) (t : H0) :
    charFun (centeredLaw B 1 1).toMeasure t = Complex.exp
      (-(↑((∑' i, ⟪bulk B.e i,t⟫_ℝ ^ 2) + ∑' j, ⟪harmonicImage j,t⟫_ℝ ^ 2) : ℂ) / 2) := by
  rw [centeredLaw, centered, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  change charFun ((block (bulk B.e) (source 1)).toMeasure ∗
    (block harmonicImage (source 1)).toMeasure) t = _
  rw [charFun_conv, block_char _ (bulk_summable B.e B.ortho), block_char _ harmonic_summable,
    ← Complex.exp_add, Complex.ofReal_add, neg_add, add_div]

end
end DiskDet.Sobolev.Neumann

