import DiskDet.RadialBiasLaw

/-! # Identifying the radial record with the explicit perimeter bias -/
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

open UniformEmbedding ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Barrier

namespace Shift

open ModeChange ModeChange.Subcritical
open ModeChange.TranslationTail (poly continuous_poly)

variable {q a : ℝ} {C : (ℕ → ℝ) → FiniteMeasure Boundary}
  (hm : Measurable (fun x => (C x : Measure Boundary)))

theorem fixed_at (hq : 0 < q) {x : ℕ → ℝ}
    (hp : 0 < Insert.perimeter a C x ∧ Insert.perimeter a C x < ⊤) :
    KernelLength.fixed (insertedKernel q a C hm) (affine q a x) =
      (Insert.rawLength a (C x)).map rim := by
  have hg : affine q a x ∈ KernelLength.good (insertedKernel q a C hm) := by
    rw [KernelLength.good,mem_setOf_eq,kernel_mass,left_inverse hq]
    exact ⟨hp.1.ne',hp.2.ne⟩
  rw [KernelLength.fixed,if_pos hg]
  change (Insert.rawLength a (C (inverseAffine q a (affine q a x)))).map rim = _
  rw [left_inverse hq]

theorem record_at (hq : 0 < q) {x : ℕ → ℝ}
    (hp : 0 < Insert.perimeter a C x ∧ Insert.perimeter a C x < ⊤) :
    let d := KernelLength.data (insertedKernel q a C hm)
    d.mass (affine q a x) = (Insert.perimeter a C x).toReal ∧
    (d.unit (affine q a x) : Measure Rim) =
      (unit (Insert.rawLength a (C x))).map rim := by
  change (KernelLength.fixed _ _ univ).toReal = _ ∧
    (KernelLength.fixed _ _ univ)⁻¹ • KernelLength.fixed _ _ = _
  rw [fixed_at hm hq hp,Measure.map_apply rim_meas MeasurableSet.univ,preimage_univ,
    unit,Measure.map_smul]
  exact ⟨rfl,rfl⟩

theorem law_eq_bias (hq : 0 < q)
    (hp : ∀ᵐ x ∂Pstd, 0 < Insert.perimeter a C x ∧ Insert.perimeter a C x < ⊤) :
    let d := KernelLength.data (insertedKernel q a C hm)
    law q a C hm = (Insert.biasLaw a C).map (d.state ∘ affine q a) := by
  let d := KernelLength.data (insertedKernel q a C hm)
  let r := 4/a^2-2
  have hZ : d.partition q a r = ∫⁻ x, ENNReal.ofReal (Insert.moment a C x) ∂Pstd := by
    rw [partition_from_standard]
    apply lintegral_congr_ae
    filter_upwards [hp] with x hx
    have he : d.mass (affine q a x) = _ := (record_at hm hq hx).1
    rw [he]
    rfl
  change d.law q a r = _
  rw [law_from_standard,hZ,Insert.biasLaw]
  apply congrArg (fun m : Measure (ℕ → ℝ) => m.map (d.state ∘ affine q a))
  apply withDensity_congr_ae
  filter_upwards [hp] with x hx
  have he : d.mass (affine q a x) = _ := (record_at hm hq hx).1
  rw [Function.comp_apply,Raw.bias,he,DiskDet.Boundary.normalize,div_eq_mul_inv]
  rfl

end Shift

end Barrier

end Chart
end DiskDet.Sobolev

