import DiskDet.StripDisintegration
import DiskDet.StripRescale

/-! # From the original embedding to the critical three-point chart

The independent Dirichlet component is recovered after taking the
limit. No split, marking identity or Haar formula for the critical
candidate is assumed.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Palm.MarkLimit.Block

theorem change_shift (t : Triple) {a : ℝ} (ha : 0 < a) (k : ℝ≥0) (z : NearCritical.Chart × Points) :
    unitImage t (weyl t) a (centerShift a k z.1,z.2) =
      centerShift a k (unitImage t (weyl t) a z) := by
  refine Prod.ext ?_ rfl
  let q := boundaryCharge a
  let c := 2/a * Real.log k
  have hq : q ≠ 0 := (charge_positive ha).ne'
  let r := cyclic t z.2
  change q • (pull r t ((1/q) • (z.1.1 - c • localCode oneImage)) + localCode (logField t r)) =
    q • (pull r t ((1/q) • z.1.1) + localCode (logField t r)) - c • localCode oneImage
  rw [smul_sub,map_sub,map_smul,map_smul,map_smul,pull_one,sub_add_eq_add_sub,
    smul_sub,smul_smul,one_div,mul_inv_cancel₀ hq,one_smul]

theorem mark_shift (a : ℝ) (k : ℝ≥0) (ν : ProbabilityMeasure NearCritical.Chart) :
    (unitRecords (centered a k ν)).toMeasure =
      (unitRecords ν).toMeasure.map (Prod.map (centerShift a k) id) := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hm := (centerShift_cont a k).measurable
  have hg := hm.prodMap (measurable_id (α := Points))
  rw [lintegral_map hF hg]
  refine (Measure.lintegral_compProd (μ := (centered a k ν).toMeasure) (κ := unitDraws) hF).trans ?_
  rw [centered,ProbabilityMeasure.toMeasure_map,
    lintegral_map (hF.lintegral_kernel_prod_right' (κ := unitDraws)) hm]
  exact (Measure.lintegral_compProd (μ := ν.toMeasure) (κ := unitDraws) (hF.comp hg)).symm

theorem rechart_shift (t : Triple) {a : ℝ} (ha : 0 < a) (k : ℝ≥0)
    (ν : ProbabilityMeasure NearCritical.Chart) :
    representative t (weyl_meas t) a (centered a k ν) =
      centered a k (representative t (weyl_meas t) a ν) := by
  apply ProbabilityMeasure.toMeasure_injective
  have hm := (centerShift_cont a k).measurable
  have hf := unitImage_meas t (weyl_meas t) a
  rw [representative,ProbabilityMeasure.toMeasure_map,mark_shift,
    Measure.map_map hf (hm.prodMap measurable_id),centered,ProbabilityMeasure.toMeasure_map,
    representative,ProbabilityMeasure.toMeasure_map,Measure.map_map hm hf]
  exact congrArg (Measure.map · (unitRecords ν).toMeasure) (funext (change_shift t ha k))

theorem combine_shift (A : SmoothBasis) (a : ℝ) (k : ℝ≥0) (ν : ProbabilityMeasure NearCritical.Chart) :
    centered a k (combined A localCode ν) = combined A localCode (centered a k ν) := by
  apply ProbabilityMeasure.toMeasure_injective
  have hm := (centerShift_cont a k).measurable
  have he := Measure.map_prod_map ν.toMeasure (gaussianLaw A.e).toMeasure hm measurable_id
  rw [Measure.map_id] at he
  rw [← ExtraField.noise_unit,← ExtraField.noise_unit,centered,ProbabilityMeasure.toMeasure_map,
    ExtraField.noise,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    Measure.map_map hm (ExtraField.add_meas 1),ExtraField.noise,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod,centered,ProbabilityMeasure.toMeasure_map,he,
    Measure.map_map (ExtraField.add_meas 1) (hm.prodMap measurable_id)]
  congr 1
  funext z
  refine Prod.ext ?_ rfl
  simp only [Function.comp_apply,Prod.map,ExtraField.add,centerShift,id_eq]
  abel

theorem critical_diffuse {P : ProbabilityMeasure Sample} (h : Valid 2 P)
    (hd : ∀ᵐ x ∂P.toMeasure, NoAtoms x.2.2.toMeasure) :
    ∀ᵐ z ∂(disk h).toMeasure, NoAtoms z.2.toMeasure := by
  rw [disk,ProbabilityMeasure.toMeasure_map,critical_unbiased]
  exact (ae_map_iff (unit_meas 2).aemeasurable Palm.diffuse_meas).mpr hd

section
variable (A : SmoothBasis) {p M : ℝ} {b D : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure Sample}
    {P : ProbabilityMeasure Sample}
    (ha : ∀ n, 0 < b n) (hs : ∀ n, b n < 2) (ht : Tendsto b atTop (𝓝 2))
    (h : ∀ n, Valid (b n) (μ n))
    (hl : Tendsto (fun n => rescale (criticalScale (b n)) (μ n)) atTop (𝓝 P))
    (hP : ∀ᵐ x ∂P.toMeasure, 0 < x.1) (hp : 0 < p)
    (hM : ∀ᶠ n in atTop,
      let R := rescale (criticalScale (b n)) (μ n)
      Integrable (fun x : Sample => x.1 ^ p) R.toMeasure ∧
      (∫ x, x.1 ^ p ∂R.toMeasure) ≤ M)
    (hd : ∀ᵐ x ∂P.toMeasure, NoAtoms x.2.2.toMeasure)
    (hD : ∀ n, 0 < D n)
    (he : ∀ n, RawEmbedding (b n) (D n) (μ n)
      (fullMeasure A (b n) (Palm.radialJ (ha n) (hs n))))

include ha hs ht h hl hP hp hM hd hD he

theorem critical_chart :
    representative target (weyl_meas target) 2 (disk (valid_two hP)) =
      combined A localCode (criticalChart A) := by
  apply critical_representative A ha hs ht (scaled_limit ha hs ht h hl hP hp hM)
    (critical_diffuse _ hd)
  intro n
  have hn : b n ∈ Ioc (0:ℝ) 2 := ⟨ha n,(hs n).le⟩
  have hi := identify_full A hn (h n) (hD n)
    (by simpa only [lengthFamily,dif_pos (hs n)] using he n)
  rw [rechart_shift target (ha n),hi.2,combine_shift]
  simp only [unitFamily,dif_pos (hs n)]

theorem critical_split :
    (representative target (weyl_meas target) 2 (disk (valid_two hP))).toMeasure.map
      (split A localCode localCoefficient) =
        (gaussianLaw A.e).toMeasure.prod (criticalChart A).toMeasure := by
  rw [critical_chart A ha hs ht h hl hP hp hM hd hD he]
  exact (endpoint_split A A).2

theorem supercritical (σ : ProbabilityMeasure ExtraField.TwoMarked)
    (hσ : ExtraField.forgetTwo σ = disk (valid_two hP))
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 2) {L : ℝ} (hL : 0 < L) :
    let ha₂ : (2:ℝ) ∈ Ioc (0:ℝ) 2 := ⟨two_pos,le_rfl⟩
    (selected target (weyl_meas target)
      (disksAt 2 (ExtraField.forgetTwo (ExtraField.withExtraField A q σ))) L).toMeasure =
      (qDisk A (globalFamily A ha₂) q 2 L.toNNReal).toMeasure.map Palm.localPair := by
  intro ha₂
  rw [family_local A ha₂ q hL]
  apply ExtraField.forget_then_select A σ _ _ hq hq' hL
  rw [hσ,critical_chart A ha hs ht h hl hP hp hM hd hD he]
  simp only [unitFamily,dif_neg (lt_irrefl (2:ℝ))]

end
end DiskDet.TripleAction.Strip
