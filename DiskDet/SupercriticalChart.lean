import DiskDet.FamilyIdentification

/-! # Choosing the three-point chart after adding a Dirichlet field

The three marks use the boundary measure of the original disk. They can be
drawn before the extra Gaussian field. The random change of chart then
transports that field by a measure-preserving map conditional on the marks.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction
open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

namespace ExtraField

def add (d : ℝ) (z : Chart × H0) : Chart := (z.1.1 + d • localCode z.2,z.1.2)

theorem add_meas (d : ℝ) : Measurable (add d) :=
  (measurable_fst.fst.add (measurable_const.smul (measurable_localCode.comp measurable_snd))).prodMk
    measurable_fst.snd

def noise (A : SmoothBasis) (d : ℝ) (ν : ProbabilityMeasure Chart) : ProbabilityMeasure Chart :=
  (ν.prod (gaussianLaw A.e)).map (add_meas d).aemeasurable

def markedAdd (d : ℝ) (z : (Chart × Points) × H0) : Chart × Points :=
  (add d (z.1.1,z.2),z.1.2)

theorem markedAdd_meas (d : ℝ) : Measurable (markedAdd d) :=
  ((add_meas d).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd

theorem mark_noise (A : SmoothBasis) (d : ℝ) (ν : ProbabilityMeasure Chart) :
    (unitRecords (noise A d ν)).toMeasure =
      ((unitRecords ν).toMeasure.prod (gaussianLaw A.e).toMeasure).map (markedAdd d) := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hG : Measurable (fun z => F (markedAdd d z)) := hF.comp (markedAdd_meas d)
  have hH := hF.lintegral_kernel_prod_right' (κ := unitDraws)
  rw [lintegral_map hF (markedAdd_meas d),lintegral_prod _ hG.aemeasurable]
  refine (Measure.lintegral_compProd (μ := (noise A d ν).toMeasure) (κ := unitDraws) hF).trans ?_
  rw [noise,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    lintegral_map hH (add_meas d),lintegral_prod _ (show Measurable (fun z => ∫⁻ w, F (add d z,w) ∂unitDraws (add d z))
      from hH.comp (add_meas d)).aemeasurable]
  refine Eq.trans ?_ (Measure.lintegral_compProd (μ := ν.toMeasure) (κ := unitDraws)
    (hG.lintegral_prod_right' (ν := (gaussianLaw A.e).toMeasure))).symm
  apply lintegral_congr
  intro x
  have hm : Measurable (fun z : H0 × Points => F (add d (x,z.1),z.2)) :=
    hF.comp (((add_meas d).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  exact lintegral_lintegral_swap (μ := (gaussianLaw A.e).toMeasure) (ν := unitDraws x)
    (f := fun y w => F (add d (x,y),w)) hm.aemeasurable

theorem change_add (t : Triple) {β : ℝ} (hb : 0 < β) (d : ℝ)
    (z : (Chart × Points) × H0) :
    unitImage t (weyl t) β (markedAdd d z) =
      add d (unitImage t (weyl t) β z.1,(onDensity (cyclic t z.1.2) t).adjoint z.2) := by
  refine Prod.ext ?_ rfl
  let r := cyclic t z.1.2
  let b := boundaryCharge β
  have h : b ≠ 0 := (charge_positive hb).ne'
  change b • (pull r t ((1/b) • (z.1.1.1 + d • localCode z.2)) + localCode (logField t r)) =
    b • (pull r t ((1/b) • z.1.1.1) + localCode (logField t r)) +
      d • localCode ((onDensity r t).adjoint z.2)
  simp only [map_smul,map_add,pull_code,smul_add,smul_smul,one_div,mul_inv_cancel₀ h,mul_inv_cancel_left₀ h,one_smul]
  abel

/-- The new Gaussian stays independent after drawing the three boundary marks. -/
theorem representative_noise (t : Triple) (A : SmoothBasis) {β : ℝ} (hb : 0 < β)
    (d : ℝ) (ν : ProbabilityMeasure Chart) :
    representative t (weyl_meas t) β (noise A d ν) =
      noise A d (representative t (weyl_meas t) β ν) := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (unitRecords ν).toMeasure
  let G := (gaussianLaw A.e).toMeasure
  have hf := unitImage_meas t (weyl_meas t) β
  have hr := random_gff t ((cyclic_meas t).comp (measurable_snd (α := Chart))) μ A A
  have he := Measure.map_prod_map μ G hf measurable_id
  rw [Measure.map_id] at he
  rw [representative,ProbabilityMeasure.toMeasure_map,mark_noise,Measure.map_map hf (markedAdd_meas d)]
  conv_rhs =>
    rw [noise,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
      representative,ProbabilityMeasure.toMeasure_map,he,
      Measure.map_map (add_meas d) (hf.prodMap measurable_id),← hr.map_eq,
      Measure.map_map ((add_meas d).comp (hf.prodMap measurable_id)) hr.measurable]
  exact congrArg (Measure.map · (μ.prod G)) (funext (change_add t hb d))

variable (A : SmoothBasis) {q : ℝ}

/-- Rotate two independent fields while leaving the underlying chart and
its boundary measure unchanged. -/
theorem rotate_noise (hq : 0 < q) (hq' : q ≤ 2) (ν : ProbabilityMeasure Chart) :
    noise A (Real.sqrt (4-q^2)/q) (noise A 1 ν) = noise A (2/q) ν := by
  let G := (gaussianLaw A.e).toMeasure
  let c := Real.sqrt (4-q^2)
  let R := fun z : H0 × H0 => (q/2) • z.1 + (c/2) • z.2
  have hr : Measurable R := by unfold R; fun_prop
  have hv : (G.prod G).map R = G := by
    let S := fun z : H0 × H0 => (q/2) • z.2 + (c/2) • z.1
    have hs : Measurable S := by unfold S; fun_prop
    change (G.prod G).map (S ∘ Prod.swap) = G
    rw [← Measure.map_map hs measurable_swap,Measure.prod_swap]
    exact rotate_G A hq hq'
  have hf := Measure.map_prod_map (ν.toMeasure.prod G) G (add_meas 1) measurable_id
  rw [Measure.map_id] at hf
  have hk := Measure.map_prod_map ν.toMeasure (G.prod G) measurable_id hr
  rw [Measure.map_id,hv] at hk
  apply ProbabilityMeasure.toMeasure_injective
  simp only [noise,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  rw [hf,Measure.map_map (add_meas _) ((add_meas 1).prodMap measurable_id)]
  conv_rhs =>
    rw [hk,Measure.map_map (add_meas _) (measurable_id.prodMap hr),← Measure.prodAssoc_prod,
      Measure.map_map ((add_meas _).comp (measurable_id.prodMap hr))
        MeasurableEquiv.prodAssoc.measurable]
  congr 1
  funext z
  refine Prod.ext ?_ rfl
  change z.1.1.1 + (1:ℝ) • localCode z.1.2 + (c/q) • localCode z.2 =
    z.1.1.1 + (2/q) • localCode ((q/2) • z.1.2 + (c/2) • z.2)
  rw [map_add,map_smul,map_smul,smul_add,smul_smul,smul_smul,
    show 2/q * (q/2) = 1 by field_simp,
    show 2/q * (c/2) = c/q by ring,add_assoc]

theorem noise_at_length (q L : ℝ) (ν : ProbabilityMeasure Chart) :
    (atLength 2 L (noise A (2/q) ν)).toMeasure = fullAt A q 2 L ν := by
  have he := Measure.map_prod_map ν.toMeasure (gaussianLaw A.e).toMeasure
    (put_meas 2 L) measurable_id
  rw [Measure.map_id] at he
  rw [atLength_eval,noise,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    Measure.map_map (put_meas 2 L) (add_meas _),fullAt,atLength_eval,he,
    Measure.map_map (addBulk_meas _) ((put_meas 2 L).prodMap measurable_id)]
  congr 1
  funext z
  refine Prod.ext ?_ rfl
  simp only [Function.comp_apply,Prod.map,putLength,coefficients,addBulk,add,id_eq,
    boundaryCharge,smul_add,smul_smul]
  norm_num
  module

/-- Attach the independent noise before drawing marks. The selected law at
perimeter L is the disk constructed by restoring the new bulk directly.
Both sides here are Weyl fields. Multiplying the field by q gives the
Liouville convention of Proposition 3.5. -/
theorem select_supercritical (t : Triple) (hq : 0 < q) (hq' : q ≤ 2)
    (ν : ProbabilityMeasure Chart) {L : ℝ} (hl : 0 < L) :
    (selected t (weyl_meas t)
      (disksAt 2 (noise A (Real.sqrt (4-q^2)/q) (noise A 1 ν))) L).toMeasure =
      fullAt A q 2 L (representative t (weyl_meas t) 2 ν) := by
  rw [selected_all t (weyl_meas t) (weyl_constants t) two_pos _ L hl,
    representative_noise t A two_pos,representative_noise t A two_pos,
    rotate_noise A hq hq',noise_at_length]

open Palm.MarkLimit.Block
theorem critical_resampling (hq : 0 < q) (hq' : q ≤ 2) {L : ℝ} (hl : 0 < L) :
    let h : (2:ℝ) ∈ Ioc (0:ℝ) 2 := ⟨two_pos,le_rfl⟩
    (selected target (weyl_meas target)
      (disksAt 2 (noise A (Real.sqrt (4-q^2)/q) (noise A 1 (unitFamily A h)))) L).toMeasure =
      (qDisk A (globalFamily A h) q 2 L.toNNReal).toMeasure.map Palm.localPair := by
  intro h
  rw [select_supercritical A target hq hq' _ hl,family_resampling A h,family_local A h q hl]

end ExtraField
end DiskDet.TripleAction
