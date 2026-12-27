import DiskDet.ChartScale
import DiskDet.ChartWeyl

/-! # Proposition 2.3 for the explicit disk group -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open HarmonicMass HalfPlane
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] prob_std

variable (c : Chart) {ι : Type} [Fintype ι]

open TwoCharge

def correctedConstant (q : ℝ) (s : (ℕ → ℝ) × ℝ) :=
  q⁻¹ • c.corrected q s.1 + s.2 • oneImage

theorem measurable_correctedConstant (q : ℝ) : Measurable (c.correctedConstant q) :=
  (measurable_const.smul ((c.measurable_corrected q).comp measurable_fst)).add
    (measurable_snd.smul measurable_const)

theorem weyl_harmonic {q : ℝ} (hq : 0 < q) :
    c.weyl ∘ harmonicConstant q = c.correctedConstant q ∘ c.newScalar q := by
  funext s
  simp only [Function.comp_apply,weyl,harmonicConstant,logDerivative,correctedConstant,
    corrected,centeredPull,newScalar,map_smul,map_add,dual_one,smul_add,smul_sub,
    smul_smul,inv_mul_cancel₀ hq.ne',one_smul,sub_smul,mul_neg,neg_smul,div_eq_inv_mul]
  abel

theorem harmonic_invariant {q : ℝ} (hq : 0 < q) :
    MeasurePreserving c.weyl (harmonicLaw q) (harmonicLaw q) := by
  refine ⟨c.measurable_weyl,?_⟩
  let A := fun z : H0 × ℝ => q⁻¹ • z.1 + z.2 • oneImage
  have ha : Measurable A := by unfold A; fun_prop
  letI := c.tilted_probability q
  have ht := Measure.map_prod_map (c.tilted q) (constantLaw q) (c.measurable_corrected q) measurable_id
  have hs := Measure.map_prod_map Pstd (constantLaw q) measurable_harmonicDistribution measurable_id
  rw [Measure.map_id,c.corrected_law q] at ht
  rw [Measure.map_id] at hs
  rw [harmonicLaw,Measure.map_map c.measurable_weyl (measurable_harmonicConstant q),
    c.weyl_harmonic hq,← Measure.map_map (c.measurable_correctedConstant q)
      (c.measurable_newScalar q),c.scalar_change hq]
  have h := congrArg (Measure.map A) (ht.symm.trans hs)
  rw [Measure.map_map ha ((c.measurable_corrected q).prodMap measurable_id),
    Measure.map_map ha (measurable_harmonicDistribution.prodMap measurable_id)] at h
  exact h

/-- Both charges are arbitrary and the law retains its unbounded scalar
coordinate with the exact density exp(−q²s) ds. -/
theorem invariant (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    MeasurePreserving c.weyl (diskLaw B p q) (diskLaw B p q) := by
  refine ⟨c.measurable_weyl,?_⟩
  have h := Measure.map_prod_map (gaussianLaw B.e).toMeasure (harmonicLaw q)
    c.dual.continuous.measurable c.measurable_weyl
  rw [(c.bulk_invariant B).map_eq,(c.harmonic_invariant hq).map_eq] at h
  have he : c.weyl ∘ attachBulk p = attachBulk p ∘ Prod.map c.dual c.weyl := by
    funext z
    rcases z with ⟨x,y⟩
    simp only [Function.comp_apply,weyl,attachBulk,Prod.map_apply,map_add,map_smul,add_assoc]
  rw [disk_decomposition B hp hq,Measure.map_map c.measurable_weyl (measurable_attachBulk p),
    he,← Measure.map_map (measurable_attachBulk p)
      (c.dual.continuous.measurable.prodMap c.measurable_weyl),← h]

end Chart
end DiskDet.Sobolev

