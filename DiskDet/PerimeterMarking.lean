import DiskDet.BoundaryBorel
import DiskDet.DiskPerimeter
import DiskDet.MobiusChart
import DiskDet.ModeChangeParameters
import DiskDet.PerimeterSampling
import DiskDet.UniformEmbedding
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Prod

/-! ## PerimeterMarking -/
section
/-!
# Perimeter marking and the change of bulk charge in Appendix B

This module uses the weak Borel perimeter of `Sobolev.DiskPair` and the
unit circle of `UniformEmbedding`. For positive length, `iid_normalized`
identifies the marking kernel with the three independent samples in the
paper. `orderedDisk_limit` proves joint weak convergence
with cyclically ordered marks for the actual field and finite length law.
Only the limiting law must have positive diffuse length almost surely.
`ordered_cutoff_limit` applies this to the coupled Gaussian projections.

* `double_integral`, `recover_unmarked` and `strip_unmarked` implement
  the two-mark bias, its removal and the strip zero-mode substitution.
* `marked_qDisk` and `marked_change` transport the marks through scaling,
  independent Gaussian addition and the change of bulk charge.
* `disk_harmonic_change` and `disk_marked_change` work on the infinite
  Weyl-field measure, before identifying a particular length readout.

These results do not identify the strip law with the insertion law, construct
the boundary chaos, or establish convergence of the critical disk itself.
-/

noncomputable section
namespace DiskDet.PerimeterDraw
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000

section WeakLengthKernel

/-! The Borel structure on the space of lengths comes from weak convergence.
Convert it to the evaluation sigma algebra used by kernels. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

open TopologicalSpace
variable {X R : Type*} [MeasurableSpace X] [TopologicalSpace X] [PseudoMetrizableSpace X]
  [BorelSpace X] [Nonempty X]
  [MeasurableSpace R] [TopologicalSpace R] [OpensMeasurableSpace R]

theorem measurable_normalize {v : R → FiniteMeasure X} (hv : Continuous v) :
    Measurable (fun r => (v r).normalize) := by
  letI : MeasurableSpace (FiniteMeasure X) := borel _
  letI : BorelSpace (FiniteMeasure X) := ⟨rfl⟩
  have hn : Measurable (fun μ : FiniteMeasure X => μ.normalize) := by
    apply measurable_of_measurable_on_compl_singleton 0
    apply PerimeterSampling.measurable_perimeter
    apply continuous_iff_continuousAt.mpr
    intro μ
    exact FiniteMeasure.tendsto_normalize_of_tendsto
      (continuous_subtype_val.tendsto μ) μ.property
  exact hn.comp hv.measurable

theorem measurable_length {v : R → FiniteMeasure X} (hv : Continuous v) :
    Measurable (fun r => (v r : Measure X)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hm : Measurable (fun r => (v r).normalize.toMeasure s) :=
    (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp (measurable_normalize hv))
  have he (r : R) : (v r : Measure X) s = ((v r).mass : ℝ≥0∞) * (v r).normalize.toMeasure s := by
    rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      (v r).self_eq_mass_mul_normalize,ENNReal.coe_mul,
      ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  simp_rw [he]
  exact (FiniteMeasure.continuous_mass.comp hv).measurable.coe_nnreal_ennreal.mul hm

omit [TopologicalSpace X] [PseudoMetrizableSpace X] [BorelSpace X] in
theorem normalized_eval (μ : FiniteMeasure X) (h : μ ≠ 0) :
    μ.normalize.toMeasure = ((μ : Measure X) univ)⁻¹ • (μ : Measure X) := by
  rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero μ h]
  ext s
  rw [Measure.smul_apply,Measure.smul_apply,Measure.nnreal_smul_coe_apply,
    ENNReal.coe_inv (μ.mass_nonzero_iff.mpr h),FiniteMeasure.ennreal_mass]
  rfl

end WeakLengthKernel

section PerimeterDraw

/-! The two concrete circle types in the paper project give the same
boundary data. Read the perimeter through its weak Borel structure and
sample on the automorphism boundary. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

open Sobolev UniformEmbedding

def rim : BoundaryPoint ≃ₜ Boundary where
  toFun x := ⟨x.val,by simp⟩
  invFun w := ⟨w.val,by simpa [Metric.mem_sphere] using w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.subtype_mk; exact continuous_subtype_val
  continuous_invFun := by apply Continuous.subtype_mk; exact continuous_subtype_val

def finite (ν : Perimeter) : FiniteMeasure BoundaryPoint := ν

def length (ν : Perimeter) : Measure Boundary :=
  (finite ν).toMeasure.map rim

instance length_finite (ν : Perimeter) : IsFiniteMeasure (length ν) := by
  unfold length
  infer_instance

theorem length_mass (ν : Perimeter) : length ν univ = (finite ν).toMeasure univ := by
  rw [length,Measure.map_apply rim.continuous.measurable MeasurableSet.univ,preimage_univ]

theorem length_meas : Measurable length :=
  (Measure.measurable_map rim rim.continuous.measurable).comp
    (measurable_length (show Continuous finite from continuous_id))

theorem back (ν : Perimeter) : (length ν).map rim.symm = (finite ν).toMeasure := by
  rw [length,Measure.map_map rim.symm.continuous.measurable rim.continuous.measurable]
  rw [show rim.symm ∘ rim = id from funext rim.symm_apply_apply,Measure.map_id]

theorem length_diffuse (ν : Perimeter) [NoAtoms (finite ν).toMeasure] :
    NoAtoms (length ν) := by
  constructor
  intro x
  rw [length,Measure.map_apply rim.continuous.measurable (measurableSet_singleton x),
    show rim ⁻¹' {x} = {rim.symm x} by ext y; exact rim.apply_eq_iff_eq_symm_apply]
  exact measure_singleton _

/-- On the zero measure use Mathlib's default probability. The exact
normalization statements below require a nonzero perimeter. -/
def draw : Kernel Perimeter Boundary :=
  Kernel.map (⟨fun ν => (finite ν).normalize.toMeasure,
    measurable_subtype_coe.comp (measurable_normalize
      (show Continuous finite from continuous_id))⟩ : Kernel Perimeter BoundaryPoint) rim

theorem draw_eval (ν : Perimeter) :
    draw ν = (finite ν).normalize.toMeasure.map rim := by
  rw [draw,Kernel.map_apply _ rim.continuous.measurable]
  rfl

instance draw_markov : IsMarkovKernel draw := by
  constructor
  intro ν
  rw [draw_eval]
  exact Measure.isProbabilityMeasure_map rim.continuous.measurable.aemeasurable

theorem draw_positive {ν : Perimeter} (h : finite ν ≠ 0) :
    draw ν = (length ν univ)⁻¹ • length ν := by
  rw [draw_eval,normalized_eval _ h,Measure.map_smul,length_mass]
  rfl

end PerimeterDraw

section PerimeterTriple

/-! The three independent marks as a single probability kernel on variable
perimeters. Its action on Borel functions is measurable before any choice of
field law or total mass distribution. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

open Sobolev UniformEmbedding
local instance : SecondCountableTopology Boundary :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

abbrev Points := Boundary × Boundary × Boundary

def iid : Kernel Perimeter Points := draw.prod (draw.prod draw)

instance iid_markov : IsMarkovKernel iid := by unfold iid; infer_instance

theorem iid_eval (ν : Perimeter) :
    iid ν = (draw ν).prod ((draw ν).prod (draw ν)) := by
  rw [iid,Kernel.prod_apply,Kernel.prod_apply]

theorem iid_normalized {ν : Perimeter} (h : finite ν ≠ 0) :
    iid ν =
      let μ := (length ν univ)⁻¹ • length ν
      μ.prod (μ.prod μ) := by
  rw [iid_eval,draw_positive h]

theorem diffuse_draw {ν : Perimeter} (h : finite ν ≠ 0)
    [NoAtoms (finite ν).toMeasure] : NoAtoms (draw ν) := by
  letI := length_diffuse ν
  rw [draw_positive h]
  exact ⟨fun x => by simp⟩

def distinct (w : Points) := w.1 ≠ w.2.1 ∧ w.1 ≠ w.2.2 ∧ w.2.1 ≠ w.2.2

theorem distinct_meas : MeasurableSet {w | distinct w} :=
  (isClosed_eq continuous_fst (continuous_fst.comp continuous_snd)).measurableSet.compl.inter
    ((isClosed_eq continuous_fst (continuous_snd.comp continuous_snd)).measurableSet.compl.inter
      (isClosed_eq (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd)).measurableSet.compl)

theorem distinct_ae {ν : Perimeter} (h : finite ν ≠ 0)
    [NoAtoms (finite ν).toMeasure] : ∀ᵐ w ∂iid ν, distinct w := by
  letI := diffuse_draw h
  rw [iid_eval]
  exact ChartLimit.three_marks_distinct (draw ν)

theorem joint_test {R : Type*} [MeasurableSpace R] {v : R → Perimeter} (hv : Measurable v)
    {F : R × Points → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun r => ∫⁻ w, F (r,w) ∂iid (v r)) :=
  hF.lintegral_kernel_prod_right' (κ := iid.comap v hv)

theorem joint_length {R : Type*} [MeasurableSpace R] {v : R → Perimeter} (hv : Measurable v)
    {F : R × Boundary → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun r => ∫⁻ z, F (r,z) ∂length (v r)) := by
  have he (ν : Perimeter) : length ν = length ν univ • draw ν := by
    by_cases h : finite ν = 0
    · simp [length,h]
    rw [draw_positive h,smul_smul,ENNReal.mul_inv_cancel _ (measure_ne_top _ _),one_smul]
    rw [length_mass,← FiniteMeasure.ennreal_mass,Ne,ENNReal.coe_eq_zero]
    exact (finite ν).mass_nonzero_iff.mpr h
  have hm : Measurable (fun r => length (v r) univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp (length_meas.comp hv)
  have he' (r : R) : (∫⁻ z, F (r,z) ∂length (v r)) =
      length (v r) univ * ∫⁻ z, F (r,z) ∂draw (v r) := by
    conv_lhs => rw [he,lintegral_smul_measure,smul_eq_mul]
  simp_rw [he']
  exact hm.mul (hF.lintegral_kernel_prod_right' (κ := draw.comap v hv))

end PerimeterTriple

section PerimeterDisintegration

/-! Mark the joint law, retaining both field and perimeter, even when the
law is infinite. On the positive diffuse locus this is precisely sampling
three independent points from ν/ν(∂D). -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

open Sobolev UniformEmbedding
open scoped ProbabilityTheory

def sample : Kernel DiskPair Points := iid.comap Prod.snd measurable_snd

instance sample_markov : IsMarkovKernel sample := by unfold sample; infer_instance

def marked (μ : Measure DiskPair) [SFinite μ] := μ ⊗ₘ sample

theorem forget (μ : Measure DiskPair) [SFinite μ] :
    (marked μ).map Prod.fst = μ := Measure.fst_compProd μ sample

theorem mark_smul (a : ℝ≥0∞) (μ : Measure DiskPair) [SFinite μ] :
    marked (a • μ) = a • marked μ := Measure.compProd_smul_left a

theorem mark_integral (μ : Measure DiskPair) [SFinite μ]
    {F : DiskPair × Points → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂marked μ) = ∫⁻ x, ∫⁻ w, F (x,w) ∂iid x.2 ∂μ :=
  Measure.lintegral_compProd hF

theorem mark_distinct (μ : Measure DiskPair) [SFinite μ]
    (hm : ∀ᵐ x ∂μ, finite x.2 ≠ 0 ∧ NoAtoms (finite x.2).toMeasure) :
    ∀ᵐ z ∂marked μ, distinct z.2 := by
  apply Measure.ae_compProd_of_ae_ae (measurable_snd distinct_meas)
  filter_upwards [hm] with x hx
  letI := hx.2
  exact distinct_ae hx.1

theorem mark_test {F : H0 × Measure Boundary × Points → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun x : DiskPair => ∫⁻ w, F (x.1,length x.2,w) ∂iid x.2) :=
  joint_test measurable_snd (F := fun z : DiskPair × Points =>
    F (z.1.1,length z.1.2,z.2))
    (hF.comp ((measurable_fst.comp measurable_fst).prodMk
      ((length_meas.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))

end PerimeterDisintegration

section PerimeterMarkScale

/-! The same mark kernel works at every positive perimeter. In particular
it commutes with the harmonic change of constant used by qDisk. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

open Sobolev UniformEmbedding

theorem mass_ne {ν : Perimeter} (h : finite ν ≠ 0) : length ν univ ≠ 0 := by
  rw [length_mass,← FiniteMeasure.ennreal_mass,Ne,ENNReal.coe_eq_zero]
  exact (finite ν).mass_nonzero_iff.mpr h

theorem length_dilate (L : ℝ≥0) (ν : Perimeter) :
    length (dilate L ν) = (L : ℝ≥0∞) • length ν := by
  change (L • (finite ν).toMeasure).map rim = _
  rw [Measure.map_smul]
  rfl

theorem finite_dilate {L : ℝ≥0} (hL : 0 < L) {ν : Perimeter} (h : finite ν ≠ 0) :
    finite (dilate L ν) ≠ 0 := by
  have hp : length (dilate L ν) univ ≠ 0 := by
    rw [length_dilate,Measure.smul_apply,smul_eq_mul]
    exact mul_ne_zero (ENNReal.coe_ne_zero.mpr hL.ne') (mass_ne h)
  intro he
  rw [length_mass,he] at hp
  exact hp rfl

theorem draw_dilate {L : ℝ≥0} (hL : 0 < L) {ν : Perimeter} (h : finite ν ≠ 0) :
    draw (dilate L ν) = draw ν := by
  rw [draw_positive (finite_dilate hL h),length_dilate,Measure.smul_apply,
    smul_eq_mul,smul_smul,ENNReal.mul_inv (Or.inl (ENNReal.coe_ne_zero.mpr hL.ne'))
      (Or.inl ENNReal.coe_ne_top),draw_positive h]
  rw [mul_comm _ ((length ν) univ)⁻¹,mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hL.ne') ENNReal.coe_ne_top,mul_one]

theorem iid_dilate {L : ℝ≥0} (hL : 0 < L) {ν : Perimeter} (h : finite ν ≠ 0) :
    iid (dilate L ν) = iid ν := by
  rw [iid_eval,iid_eval,draw_dilate hL h]

theorem background_marks (β : ℝ) {L : ℝ≥0} (hL : 0 < L)
    (x : DiskPair) (hx : finite x.2 ≠ 0) :
    sample (background β L x) = sample x :=
  iid_dilate hL hx

end PerimeterMarkScale

section PerimeterDouble

/-! Doubly marked law of a field and its finite boundary measure.
Integrating against the unnormalized product of lengths is exactly
biasing the record by its squared mass and then drawing two marks.
Forgetting and unbiasing recovers every law supported on positive mass. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal ProbabilityTheory

open Sobolev UniformEmbedding

def squareMass (x : DiskPair) := (length x.2 univ) ^ 2

theorem squareMass_meas : Measurable squareMass :=
  ((Measure.measurable_coe MeasurableSet.univ).comp (length_meas.comp measurable_snd)).pow_const 2

def doubleSample : Kernel DiskPair (Boundary × Boundary) :=
  (draw.prod draw).comap Prod.snd measurable_snd

instance double_markov : IsMarkovKernel doubleSample := by
  unfold doubleSample
  infer_instance

theorem double_density (x : DiskPair) :
    squareMass x • doubleSample x = (length x.2).prod (length x.2) := by
  have he : length x.2 univ • draw x.2 = length x.2 := by
    by_cases h : finite x.2 = 0
    · simp [length,h]
    rw [draw_positive h,smul_smul,ENNReal.mul_inv_cancel (mass_ne h) (measure_ne_top _ _),
      one_smul]
  conv_rhs => rw [← he,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  rw [squareMass,sq,doubleSample,Kernel.comap_apply,Kernel.prod_apply]

def doubleMarked (μ : Measure DiskPair) [SFinite μ] :=
  (μ.withDensity squareMass) ⊗ₘ doubleSample

theorem double_integral (μ : Measure DiskPair) [SFinite μ]
    {F : DiskPair × Boundary × Boundary → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂doubleMarked μ) =
      ∫⁻ x, ∫⁻ m, F (x,m) ∂(length x.2).prod (length x.2) ∂μ := by
  rw [doubleMarked,Measure.lintegral_compProd hF,
    lintegral_withDensity_eq_lintegral_mul μ squareMass_meas
      (hF.lintegral_kernel_prod_right' (κ := doubleSample))]
  apply lintegral_congr
  intro x
  rw [← double_density,lintegral_smul_measure,smul_eq_mul,Pi.mul_apply]

theorem recover_unmarked (μ : Measure DiskPair) [SFinite μ]
    (hm : ∀ᵐ x ∂μ, finite x.2 ≠ 0) :
    ((doubleMarked μ).map Prod.fst).withDensity (fun x => (squareMass x)⁻¹) = μ := by
  have he : (doubleMarked μ).map Prod.fst = μ.withDensity squareMass :=
    Measure.fst_compProd _ doubleSample
  rw [he]
  apply withDensity_inv_same squareMass_meas
  · filter_upwards [hm] with x hx
    exact pow_ne_zero _ (mass_ne hx)
  · exact ae_of_all _ fun x => ENNReal.pow_ne_top (measure_ne_top _ _)

end PerimeterDouble

section PerimeterStrip

/-! The zero mode of the weight-two strip. The change of variables is
an equality of Lebesgue integrals for all nonnegative tests, including
infinite values. The second formula removes the two marks. -/
open MeasureTheory Set
open scoped ENNReal

open ModeChange

def stripLength (ℓ β c : ℝ) := ℓ * Real.exp (β / 2 * c)

theorem strip_positive {ℓ : ℝ} (hℓ : 0 < ℓ) (β c : ℝ) : 0 < stripLength ℓ β c :=
  mul_pos hℓ (Real.exp_pos _)

theorem strip_jacobian {ℓ β : ℝ} (hℓ : 0 < ℓ) (hb : 0 < β) (Q c : ℝ) :
    let L := stripLength ℓ β c
    (2 / β * ℓ ^ (2*Q/β - 2) * L ^ (1 - 2*Q/β)) * (β / 2 * L) =
      Real.exp ((β-Q)*c) := by
  intro L
  have hL : 0 < L := strip_positive hℓ β c
  apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (Real.exp_pos _))
  rw [Real.log_exp,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hℓ,Real.log_rpow hL,Real.log_mul (by positivity) hL.ne',
    Real.log_div (by norm_num) hb.ne',Real.log_div hb.ne' (by norm_num)]
  unfold L stripLength
  rw [Real.log_mul hℓ.ne' (Real.exp_pos _).ne',Real.log_exp]
  field_simp
  ring

theorem strip_change {ℓ β : ℝ} (hℓ : 0 < ℓ) (hb : 0 < β) (Q : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ c : ℝ, ENNReal.ofReal (Real.exp ((β-Q)*c)) * F (stripLength ℓ β c)) =
    ∫⁻ L : ℝ in Ioi 0, ENNReal.ofReal (2 / β * ℓ ^ (2*Q/β - 2) * L ^ (1 - 2*Q/β)) * F L := by
  have hs : 0 < β / 2 := by positivity
  have hm : StrictMono (stripLength ℓ β) := fun _ _ h =>
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hs)) hℓ
  have he : stripLength ℓ β '' univ = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨c,_,rfl⟩
      exact strip_positive hℓ β c
    · intro hy
      refine ⟨Real.log (y/ℓ) / (β/2),mem_univ _,?_⟩
      rw [stripLength,mul_div_cancel₀ _ hs.ne',Real.exp_log (div_pos hy hℓ),
        mul_div_cancel₀ _ hℓ.ne']
  have hd (c : ℝ) (_ : c ∈ (univ : Set ℝ)) :
      HasDerivWithinAt (stripLength ℓ β) (β/2 * stripLength ℓ β c) univ c := by
    have ha : HasDerivAt (fun t : ℝ => β/2 * t) (β/2) c := by
      simpa using (hasDerivAt_id' c).const_mul (β/2)
    convert (ha.exp.const_mul ℓ).hasDerivWithinAt using 1
    unfold stripLength
    ring
  rw [← he,lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hd hm.injective.injOn,
    Measure.restrict_univ]
  apply lintegral_congr
  intro c
  have hL := strip_positive hℓ β c
  rw [abs_of_pos (mul_pos hs hL),← mul_assoc, mul_comm (ENNReal.ofReal (β/2 * _)),
    ← ENNReal.ofReal_mul (by positivity),strip_jacobian hℓ hb]

theorem strip_unmarked {ℓ β : ℝ} (hℓ : 0 < ℓ) (hb : 0 < β) (F : ℝ → ℝ≥0∞) :
    (∫⁻ c : ℝ, ENNReal.ofReal (Real.exp ((β-boundaryCharge β)*c)) *
      ((ENNReal.ofReal (stripLength ℓ β c ^ 2))⁻¹ * F (stripLength ℓ β c))) =
    ∫⁻ L : ℝ in Ioi 0, ENNReal.ofReal
      (2 / β * ℓ ^ (2*boundaryCharge β/β - 2) * L ^ (-2 - 4/β^2)) * F L := by
  rw [strip_change hℓ hb (boundaryCharge β) (fun L => (ENNReal.ofReal (L^2))⁻¹ * F L)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro L hL
  change 0 < L at hL
  have he : -2 - 4/β^2 = (1 - 2*boundaryCharge β/β) - (2:ℕ) := by
    unfold boundaryCharge
    push_cast
    field_simp
    ring
  dsimp only
  rw [he,Real.rpow_sub hL _ (↑(2:ℕ)),Real.rpow_natCast,← mul_div_assoc _ _ (L^2),
    ENNReal.ofReal_div_of_pos (sq_pos_of_pos hL),div_eq_mul_inv _ (ENNReal.ofReal (L^2)),← mul_assoc]

end PerimeterStrip

section PerimeterMarkGaussian

/-! The three marks can be sampled on the unit disk, before either
rescaling or adding the independent zero-boundary Gaussian field. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

open Sobolev UniformEmbedding

theorem iid_dilate_all {L : ℝ≥0} (hL : 0 < L) (ν : Perimeter) :
    iid (dilate L ν) = iid ν := by
  by_cases h : finite ν = 0
  · have he : dilate L ν = ν := by
      change L • finite ν = finite ν
      rw [h,smul_zero]
    rw [he]
  exact iid_dilate hL h

def liftField (p β : ℝ) (L : ℝ≥0) (z : (DiskPair × Points) × H0) :
    DiskPair × Points :=
  (addGaussian p (background β L z.1.1,z.2),z.1.2)

theorem lift_meas (p β : ℝ) (L : ℝ≥0) : Measurable (liftField p β L) :=
  ((continuous_addGaussian p).measurable.comp
    (((background_continuous β L).measurable.comp
      (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).prodMk
    (measurable_snd.comp measurable_fst)

theorem marked_qDisk (B : SmoothBasis) (ρ : Ensemble) (p β : ℝ)
    {L : ℝ≥0} (hL : 0 < L) :
    marked (qDisk B ρ p β L).toMeasure =
      ((marked ρ.toMeasure).prod (gaussianLaw B.e).toMeasure).map (liftField p β L) := by
  letI : SFinite (marked ρ.toMeasure) := by unfold marked; infer_instance
  apply Measure.ext_of_lintegral
  intro F hF
  have htest : Measurable (fun x : DiskPair => ∫⁻ w, F (x,w) ∂iid x.2) :=
    joint_test measurable_snd hF
  have hg := (continuous_addGaussian p).measurable
  have hb := (background_continuous β L).measurable
  rw [mark_integral _ hF,lintegral_map hF (lift_meas p β L),qDisk,jointLaw,
    ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    lintegral_map htest hg,lintegral_prod_symm' (fun a => ∫⁻ w, F (addGaussian p a,w) ∂iid (addGaussian p a).2) (htest.comp hg),
    lintegral_prod_symm' (fun a => F (liftField p β L a)) (hF.comp (lift_meas p β L))]
  apply lintegral_congr
  intro g
  have hleft : Measurable (fun x : DiskPair =>
      ∫⁻ w, F (addGaussian p (x,g),w) ∂iid (addGaussian p (x,g)).2) :=
    htest.comp (hg.comp measurable_prodMk_right)
  have hright : Measurable (fun z => F (liftField p β L (z,g))) :=
    hF.comp ((lift_meas p β L).comp measurable_prodMk_right)
  rw [scaled,ProbabilityMeasure.toMeasure_map,lintegral_map hleft hb,mark_integral _ hright]
  apply lintegral_congr
  intro x
  change (∫⁻ w, F (liftField p β L ((x,w),g)) ∂iid (dilate L x.2)) = _
  rw [iid_dilate_all hL]

end PerimeterMarkGaussian

section PerimeterBulkScale

/-! Multiplying the recovered zero-boundary component by p/q changes
the bulk charge from p to q. The same transformation works on the
three-mark space, without sampling any new points. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

open Sobolev UniformEmbedding

variable (B : SmoothBasis)

def changeBulk (p q : ℝ) (w : H0) :=
  extractHarmonic B.e w + (p/q) • (w - extractHarmonic B.e w)

theorem change_meas (p q : ℝ) : Measurable (changeBulk B p q) :=
  (measurable_extractHarmonic B.e).add
    (measurable_const.smul (measurable_id.sub (measurable_extractHarmonic B.e)))

def changeRecord (p q : ℝ) (x : DiskPair × Points) : DiskPair × Points :=
  ((changeBulk B p q x.1.1,x.1.2),x.2)

theorem record_meas (p q : ℝ) : Measurable (changeRecord B p q) :=
  (((change_meas B p q).comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_fst)).prodMk measurable_snd

theorem change_eval {p : ℝ} (hp : 0 < p) (q : ℝ) (g h : H0)
    (he : extractHarmonic B.e (h + (1/p) • g) = h) :
    changeBulk B p q (h + (1/p) • g) = h + (1/q) • g := by
  rw [changeBulk,he,add_sub_cancel_left,smul_smul,
    show p/q * (1/p) = 1/q by rw [div_mul_div_comm,mul_comm q, mul_div_mul_left _ _ hp.ne']]

theorem marked_change (ρ : Ensemble) (hρ : ∀ᵐ x ∂ρ.toMeasure, WeakHarmonic x.1)
    {p : ℝ} (hp : 0 < p) (q β : ℝ) {L : ℝ≥0} (hL : 0 < L) :
    (marked (qDisk B ρ p β L).toMeasure).map (changeRecord B p q) =
      marked (qDisk B ρ q β L).toMeasure := by
  let μ := marked ρ.toMeasure
  let γ := (gaussianLaw B.e).toMeasure
  let H := fun z : (DiskPair × Points) × H0 => (background β L z.1.1).1
  letI : IsProbabilityMeasure μ := ⟨by
    rw [show μ = marked ρ.toMeasure from rfl,marked,Measure.compProd_apply_univ,measure_univ]⟩
  have hg : MeasurePreserving Prod.snd (μ.prod γ) γ := measurePreserving_snd
  have hf : MeasurePreserving Prod.fst μ ρ.toMeasure := ⟨measurable_fst,forget _⟩
  have hx : MeasurePreserving (fun z : (DiskPair × Points) × H0 => z.1.1)
      (μ.prod γ) ρ.toMeasure := hf.comp measurePreserving_fst
  have hh : ∀ᵐ z ∂μ.prod γ, WeakHarmonic (H z) := by
    filter_upwards [hx.quasiMeasurePreserving.ae hρ] with z hz
    exact (hz.add (weakHarmonic_one.smul _)).smul _
  have he := (projection_recovery B.e B.ortho (1/p) hg hh).2.2.2.2
  rw [marked_qDisk B ρ p β hL,marked_qDisk B ρ q β hL,
    Measure.map_map (record_meas B p q) (lift_meas p β L)]
  apply Measure.map_congr
  filter_upwards [he] with z hz
  rw [add_comm] at hz
  exact Prod.ext (Prod.ext (change_eval B hp q z.2 (H z) hz) rfl) rfl

end PerimeterBulkScale

section PerimeterDiskScale

/-! The infinite Weyl-field measure admits the same bulk change,
with no change of the recovered harmonic field or of the zero mode. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

open Sobolev TwoCharge SequenceLaw Readout

def resize (p : ℝ) : Sample → Sample := Prod.map (Prod.map (Readout.scale (1/p)) id) id

theorem resize_meas (p : ℝ) : Measurable (resize p) := by
  have hm : Measurable (Readout.scale (1/p)) := by unfold Readout.scale; fun_prop
  exact (hm.prodMap measurable_id).prodMap measurable_id

theorem resize_preserving {p : ℝ} (hp : 0 < p) (b : ℝ) :
    MeasurePreserving (resize p) (reference 1 b) (reference p b) := by
  refine ⟨resize_meas p,?_⟩
  have hm : Measurable (Readout.scale (1/p)) := by unfold Readout.scale; fun_prop
  have h : (source 1).map (Readout.scale (1/p)) = source p := full_transport_law one_pos hp
  rw [reference,resize,← Measure.map_prod_map _ _ (hm.prodMap measurable_id) measurable_id,
    ← Measure.map_prod_map _ _ hm measurable_id,h,Measure.map_id,Measure.map_id]
  rfl

variable (B : SmoothBasis)

def coupled (p : ℝ) := realize (bulk B.e) harmonicImage oneImage ∘ resize p

def residual (z : Sample) := field id harmonicImage z.1.2 + z.2 • oneImage

theorem coupled_law {p : ℝ} (hp : 0 < p) (b : ℝ) :
    MeasurePreserving (coupled B p) (reference 1 b) (diskLaw B p b) := by
  refine ⟨(measurable_realize _ _ _).comp (resize_meas p),?_⟩
  rw [coupled,← Measure.map_map (measurable_realize _ _ _) (resize_meas p),
    (resize_preserving hp b).map_eq]
  rfl

theorem coupled_bulk (p b : ℝ) :
    ∀ᵐ z ∂reference 1 b, coupled B p z =
      residual z + (1/p) • field id (bulk B.e) z.1.1 := by
  have ha := Quenched.gaussian_partial_ae _ (bulk_summable B.e B.ortho)
  unfold reference
  rw [standard_source]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_fst.ae ha)] with z hz
  have he := field_scale id (bulk B.e) z.1.1 hz (1/p)
  have hf : field id (bulk B.e) z.1.1 = _ := hz.limUnder_eq
  change field id (bulk B.e) (Readout.scale (1/p) z.1.1) + field id harmonicImage z.1.2 +
    z.2 • oneImage = _
  rw [he,hf,residual]
  abel

theorem coupled_extract {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    ∀ᵐ z ∂reference 1 b, extractHarmonic B.e (coupled B p z) = residual z := by
  have h := decode_realize_ae (probes B.e B.ortho) (bulk_summable B.e B.ortho)
    harmonic_summable hp hb
  filter_upwards [(resize_preserving hp b).quasiMeasurePreserving.ae h] with z hz
  have he : coords B.e (coupled B p z) = (resize p z).1.1 :=
    congrArg (fun a : Sample => a.1.1) hz
  rw [extractHarmonic,he]
  change field id (bulk B.e) (resize p z).1.1 + field id harmonicImage z.1.2 +
    z.2 • oneImage - _ = _
  unfold residual
  abel

theorem coupled_change {p b : ℝ} (hp : 0 < p) (hb : 0 < b) (q : ℝ) :
    ∀ᵐ z ∂reference 1 b, changeBulk B p q (coupled B p z) = coupled B q z := by
  filter_upwards [coupled_bulk B p b,coupled_bulk B q b,coupled_extract B hp hb] with z h k e
  rw [h] at e
  rw [h,k,change_eval B hp q _ _ e]

end PerimeterDiskScale

section PerimeterJointScale

/-! Joint change of bulk charge in the infinite measure. This applies to
every Borel readout of the harmonic part, in particular to a recovered
length. It does not assume the unmarked embedding identity. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

open Sobolev UniformEmbedding

variable (B : SmoothBasis) {p q b : ℝ} (hp : 0 < p) (hq : 0 < q) (hb : 0 < b)
include hp hq hb

theorem disk_change :
    (diskLaw B p b).map (changeBulk B p q) = diskLaw B q b := by
  rw [← (coupled_law B hp b).map_eq,← (coupled_law B hq b).map_eq,
    Measure.map_map (change_meas B p q) (coupled_law B hp b).measurable]
  exact Measure.map_congr (coupled_change B hp hb q)

theorem disk_harmonic_change :
    (diskLaw B p b).map (fun w => (changeBulk B p q w,extractHarmonic B.e w)) =
      (diskLaw B q b).map (fun w => (w,extractHarmonic B.e w)) := by
  rw [← (coupled_law B hp b).map_eq,← (coupled_law B hq b).map_eq,
    Measure.map_map ((change_meas B p q).prodMk (measurable_extractHarmonic B.e))
      (coupled_law B hp b).measurable,
    Measure.map_map (measurable_id'.prodMk (measurable_extractHarmonic B.e))
      (coupled_law B hq b).measurable]
  apply Measure.map_congr
  filter_upwards [coupled_change B hp hb q,coupled_extract B hp hb,coupled_extract B hq hb]
    with z he ha hc
  exact Prod.ext he (ha.trans hc.symm)

theorem disk_test {T : H0 × H0 → ℝ≥0∞} (ht : Measurable T) :
    (∫⁻ w, T (changeBulk B p q w,extractHarmonic B.e w) ∂diskLaw B p b) =
    ∫⁻ w, T (w,extractHarmonic B.e w) ∂diskLaw B q b := by
  have he := congrArg (fun μ => ∫⁻ z, T z ∂μ) (disk_harmonic_change B hp hq hb)
  dsimp only at he
  rw [lintegral_map ht ((change_meas B p q).prodMk (measurable_extractHarmonic B.e)),
    lintegral_map ht (measurable_id'.prodMk (measurable_extractHarmonic B.e))] at he
  exact he

theorem disk_marked_change {J : H0 → Perimeter} (hJ : Measurable J)
    {F : H0 × Measure Boundary × Points → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w, ∫⁻ m, F (changeBulk B p q w,length (J (extractHarmonic B.e w)),m)
      ∂iid (J (extractHarmonic B.e w)) ∂diskLaw B p b) =
    ∫⁻ w, ∫⁻ m, F (w,length (J (extractHarmonic B.e w)),m)
      ∂iid (J (extractHarmonic B.e w)) ∂diskLaw B q b := by
  refine disk_test B hp hq hb (T := fun z =>
    ∫⁻ m, F (z.1,length (J z.2),m) ∂iid (J z.2)) ?_
  exact joint_test (v := fun z : H0 × H0 => J z.2) (hJ.comp measurable_snd)
    (F := fun a : (H0 × H0) × Points => F (a.1.1,length (J a.1.2),a.2))
    (hF.comp ((measurable_fst.comp measurable_fst).prodMk
      ((length_meas.comp (hJ.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)))

end PerimeterJointScale

section PerimeterMarkLimit

/-! Weak convergence with the three labelled samples. Normalization is
continuous at a nonzero limiting perimeter even for varying total mass. -/
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal

open Sobolev UniformEmbedding
local instance countableRim : SecondCountableTopology Boundary :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

def pointLaw (ν : Perimeter) : ProbabilityMeasure Boundary :=
  (finite ν).normalize.map rim.continuous.measurable.aemeasurable

theorem pointLaw_eq (ν : Perimeter) : (pointLaw ν).toMeasure = draw ν := (draw_eval ν).symm

def tripleLaw (ν : Perimeter) : ProbabilityMeasure Points :=
  (pointLaw ν).prod ((pointLaw ν).prod (pointLaw ν))

theorem tripleLaw_eq (ν : Perimeter) : (tripleLaw ν).toMeasure = iid ν := by
  rw [iid_eval,← pointLaw_eq]
  rfl

theorem pointLaw_continuousAt {ν : Perimeter} (h : finite ν ≠ 0) :
    ContinuousAt pointLaw ν := by
  have hf : Continuous finite := continuous_id
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (FiniteMeasure.tendsto_normalize_of_tendsto (hf.tendsto ν) h) rim.continuous

theorem tripleLaw_continuousAt {ν : Perimeter} (h : finite ν ≠ 0) :
    ContinuousAt tripleLaw ν := by
  have hd := pointLaw_continuousAt h
  have hp : ContinuousAt (fun μ => (pointLaw μ).prod (pointLaw μ)) ν :=
    ProbabilityMeasure.continuous_prod.continuousAt.comp (hd.prodMk_nhds hd)
  exact ProbabilityMeasure.continuous_prod.continuousAt.comp (hd.prodMk_nhds hp)

variable {R : Type*} [MeasurableSpace R] [TopologicalSpace R] [SecondCountableTopology R]
  [PseudoMetrizableSpace R] [OpensMeasurableSpace R] {v : R → Perimeter}

omit [MeasurableSpace R] [SecondCountableTopology R] [PseudoMetrizableSpace R]
  [OpensMeasurableSpace R] in
theorem pointLaw_continuous (hv : Continuous v) (hn : ∀ r, finite (v r) ≠ 0) :
    Continuous (pointLaw ∘ v) :=
  continuous_iff_continuousAt.mpr fun r => (pointLaw_continuousAt (hn r)).comp hv.continuousAt

open PerimeterSampling

def markRecords (hv : Continuous v) (hn : ∀ r, finite (v r) ≠ 0) (μ : ProbabilityMeasure R) :=
  markedLaw μ (pointLaw ∘ v) (measurable_perimeter (pointLaw_continuous hv hn))

theorem tendsto_records {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure R}
    {ρ : ProbabilityMeasure R} (h : Tendsto μ l (𝓝 ρ)) (hv : Continuous v)
    (hn : ∀ r, finite (v r) ≠ 0) :
    Tendsto (fun i => markRecords hv hn (μ i)) l (𝓝 (markRecords hv hn ρ)) :=
  tendsto_three_marks h _ (pointLaw_continuous hv hn)

omit [SecondCountableTopology R] [PseudoMetrizableSpace R] in
theorem records_distinct (ρ : ProbabilityMeasure R) (hv : Continuous v)
    (hn : ∀ r, finite (v r) ≠ 0)
    (hd : ∀ᵐ r ∂ρ.toMeasure, NoAtoms (finite (v r)).toMeasure) :
    ∀ᵐ z ∂(markRecords hv hn ρ).toMeasure, distinct z.2 := by
  apply three_marks_distinct
  filter_upwards [hd] with r hr
  letI := hr
  change NoAtoms (pointLaw (v r)).toMeasure
  rw [pointLaw_eq]
  exact diffuse_draw (hn r)

end PerimeterMarkLimit

section PerimeterPortmanteau

/-! A discontinuity set of zero probability under the limiting law suffices.
The approximating probabilities may charge that set. -/
open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal

theorem map_ae_continuous {X Y ι : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [PseudoMetrizableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [OpensMeasurableSpace Y] {l : Filter ι} [l.IsCountablyGenerated]
    {μ : ι → ProbabilityMeasure X} {ρ : ProbabilityMeasure X} (h : Tendsto μ l (𝓝 ρ))
    {f : X → Y} (hf : Measurable f) (hc : ∀ᵐ x ∂ρ.toMeasure, ContinuousAt f x) :
    Tendsto (fun i => (μ i).map hf.aemeasurable) l (𝓝 (ρ.map hf.aemeasurable)) := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  apply tendsto_of_forall_isOpen_le_liminf
  intro G hG
  refine (le_liminf_iff (isCoboundedUnder_ge_of_le (x := 1) l (by simp))
    (by isBoundedDefault)).2 fun r hr => ?_
  have he : f ⁻¹' G =ᵐ[ρ.toMeasure] interior (f ⁻¹' G) := by
    filter_upwards [hc] with x hx
    exact propext ⟨fun hxG => mem_interior_iff_mem_nhds.mpr (hx (hG.mem_nhds hxG)),
      fun hi => (show interior (f ⁻¹' G) ⊆ f ⁻¹' G from interior_subset) hi⟩
  have hlt : (r : ℝ≥0∞) < ρ.toMeasure (interior (f ⁻¹' G)) := by
    rw [← measure_congr he,← Measure.map_apply hf hG.measurableSet,
      ← ProbabilityMeasure.toMeasure_map (ν := ρ) (f := f) hf.aemeasurable,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact ENNReal.coe_lt_coe.mpr hr
  have hb := hlt.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h isOpen_interior)
  filter_upwards [eventually_lt_of_lt_liminf hb] with i hi
  apply ENNReal.coe_lt_coe.mp
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply hf hG.measurableSet]
  exact hi.trans_le (measure_mono interior_subset)

end PerimeterPortmanteau

section PerimeterCyclic

/-! Pass from labelled draws to the counterclockwise triples of the
three-point chart. The value assigned at a collision is irrelevant for
a diffuse perimeter and may be chosen arbitrarily. -/
open MeasureTheory Filter Topology Set TopologicalSpace

open Sobolev UniformEmbedding MobiusChart
open scoped Classical
local instance countableCyclic : SecondCountableTopology Boundary :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

theorem distinct_open : IsOpen {w | distinct w} :=
  (isClosed_eq continuous_fst (continuous_fst.comp continuous_snd)).isOpen_compl.inter
    ((isClosed_eq continuous_fst (continuous_snd.comp continuous_snd)).isOpen_compl.inter
      (isClosed_eq (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd)).isOpen_compl)

def labelled (w : {m : Points // distinct m}) : LabelledTriple :=
  ⟨(w.val.1.val,w.val.2.1.val,w.val.2.2.val),
   w.val.1.property,w.val.2.1.property,w.val.2.2.property,
   fun e => w.property.1 (Subtype.ext e), fun e => w.property.2.1 (Subtype.ext e),
   fun e => w.property.2.2 (Subtype.ext e)⟩

theorem labelled_cont : Continuous labelled := by
  apply continuous_induced_rng.mpr
  exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    ((continuous_subtype_val.comp
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
    (continuous_subtype_val.comp
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))

def cyclic (t : Triple) (w : Points) : Triple :=
  if h : w ∈ {m | distinct m} then sortMarks (labelled ⟨w,h⟩) else t

theorem cyclic_eq (t : Triple) {w : Points} (h : distinct w) :
    cyclic t w = sortMarks (labelled ⟨w,h⟩) := dif_pos h

theorem cyclic_meas (t : Triple) : Measurable (cyclic t) :=
  Measurable.dite (measurable_sortMarks.comp labelled_cont.measurable)
    (g := fun _ => t) measurable_const distinct_meas

theorem cyclic_cont (t : Triple) {w : Points} (h : distinct w) :
    ContinuousAt (cyclic t) w := by
  have hc : ContinuousOn (cyclic t) {m | distinct m} := by
    rw [continuousOn_iff_continuous_restrict]
    have he : ({m | distinct m} : Set Points).restrict (cyclic t) = sortMarks ∘ labelled :=
      funext fun x => cyclic_eq t x.property
    rw [he]
    exact continuous_sortMarks.comp labelled_cont
  exact hc.continuousAt (distinct_open.mem_nhds h)

variable {R : Type*} [MeasurableSpace R] [TopologicalSpace R] [SecondCountableTopology R]
  [PseudoMetrizableSpace R] [OpensMeasurableSpace R] {v : R → Perimeter}

def orderedRecords (t : Triple) (hv : Continuous v) (hn : ∀ r, finite (v r) ≠ 0)
    (ρ : ProbabilityMeasure R) : ProbabilityMeasure (R × Triple) :=
  (markRecords hv hn ρ).map (measurable_id.prodMap (cyclic_meas t)).aemeasurable

omit [SecondCountableTopology R] [PseudoMetrizableSpace R] in
theorem ordered_unique (t u : Triple) (ρ : ProbabilityMeasure R) (hv : Continuous v)
    (hn : ∀ r, finite (v r) ≠ 0)
    (hd : ∀ᵐ r ∂ρ.toMeasure, NoAtoms (finite (v r)).toMeasure) :
    orderedRecords t hv hn ρ = orderedRecords u hv hn ρ := by
  apply Subtype.ext
  apply Measure.map_congr
  filter_upwards [records_distinct ρ hv hn hd] with z hz
  exact Prod.ext rfl ((cyclic_eq t hz).trans (cyclic_eq u hz).symm)

theorem tendsto_ordered {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μ : ι → ProbabilityMeasure R} {ρ : ProbabilityMeasure R} (h : Tendsto μ l (𝓝 ρ))
    (t : Triple) (hv : Continuous v) (hn : ∀ r, finite (v r) ≠ 0)
    (hd : ∀ᵐ r ∂ρ.toMeasure, NoAtoms (finite (v r)).toMeasure) :
    Tendsto (fun i => orderedRecords t hv hn (μ i)) l (𝓝 (orderedRecords t hv hn ρ)) := by
  apply map_ae_continuous (tendsto_records h hv hn) (measurable_id.prodMap (cyclic_meas t))
  filter_upwards [records_distinct ρ hv hn hd] with z hz
  exact continuous_fst.continuousAt.prodMk_nhds ((cyclic_cont t hz).comp continuous_snd.continuousAt)

end PerimeterCyclic

section PerimeterRecordTest

/-! Express the weak limits through the same marking kernel used in the
integral formulas on the infinite law. -/
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open scoped ENNReal

open Sobolev UniformEmbedding MobiusChart PerimeterSampling

variable {R : Type*} [MeasurableSpace R] [TopologicalSpace R]
  [OpensMeasurableSpace R] {v : R → Perimeter}

theorem records_test (ρ : ProbabilityMeasure R) (hv : Continuous v)
    (hn : ∀ r, finite (v r) ≠ 0)
    {F : R × Points → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂(markRecords hv hn ρ).toMeasure) =
      ∫⁻ r, ∫⁻ m, F (r,m) ∂iid (v r) ∂ρ.toMeasure := by
  let K := conditionalMarks (pointLaw ∘ v)
  have hk : Measurable K := measurable_conditionalMarks
    (measurable_perimeter (pointLaw_continuous hv hn))
  change (∫⁻ z, F z ∂ρ.toMeasure.bind (fun r => (K r).toMeasure)) = _
  rw [Measure.lintegral_bind (μ := fun r => (K r).toMeasure)
    (measurable_subtype_coe.comp hk).aemeasurable hF.aemeasurable]
  apply lintegral_congr
  intro r
  change (∫⁻ z, F z ∂(Measure.dirac r).prod (tripleLaw (v r)).toMeasure) = _
  rw [tripleLaw_eq,lintegral_prod _ hF.aemeasurable,lintegral_dirac']
  exact hF.lintegral_prod_right'

theorem ordered_test (t : Triple) (ρ : ProbabilityMeasure R) (hv : Continuous v)
    (hn : ∀ r, finite (v r) ≠ 0)
    {F : R × Triple → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂(orderedRecords t hv hn ρ).toMeasure) =
      ∫⁻ r, ∫⁻ m, F (r,cyclic t m) ∂iid (v r) ∂ρ.toMeasure := by
  have ht : Measurable (Prod.map (id : R → R) (cyclic t)) :=
    measurable_id.prodMap (cyclic_meas t)
  rw [orderedRecords,ProbabilityMeasure.toMeasure_map,lintegral_map hF ht]
  exact records_test ρ hv hn (hF.comp ht)

end PerimeterRecordTest

section PerimeterTopology

/-! The actual weak space of finite perimeters admits a countable base and
a compatible pseudometric. Add a fixed probability before normalizing to
obtain continuous coordinates even at the zero measure. -/
open MeasureTheory Filter Topology TopologicalSpace
open scoped NNReal BoundedContinuousFunction

open Sobolev
attribute [local instance] ModeChange.TranslationTail.boundarySecondCountable
  ModeChange.TranslationTail.boundaryBorel

def anchor : ProbabilityMeasure BoundaryPoint := diracProba (Classical.arbitrary _)

def padded (ν : Perimeter) := finite ν + anchor.toFiniteMeasure

theorem padded_nonzero (ν : Perimeter) : padded ν ≠ 0 := by
  apply (padded ν).mass_nonzero_iff.mp
  change (finite ν + anchor.toFiniteMeasure) Set.univ ≠ 0
  rw [FiniteMeasure.coeFn_add,Pi.add_apply]
  change (finite ν).mass + anchor.toFiniteMeasure.mass ≠ 0
  rw [ProbabilityMeasure.mass_toFiniteMeasure]
  positivity

theorem padded_test (ν : Perimeter) (f : BoundaryPoint →ᵇ ℝ≥0) :
    (padded ν).testAgainstNN f =
      (finite ν).testAgainstNN f + anchor.toFiniteMeasure.testAgainstNN f := by
  rw [← ENNReal.coe_inj,ENNReal.coe_add]
  simp only [FiniteMeasure.testAgainstNN_coe_eq,padded,FiniteMeasure.toMeasure_add,
    lintegral_add_measure]

theorem padded_cont : Continuous padded := by
  apply continuous_iff_continuousAt.mpr
  intro ν
  apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
  intro f
  simp_rw [padded_test]
  exact (FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp
    ((show Continuous finite from continuous_id).tendsto ν) f).add tendsto_const_nhds

def massChart (ν : Perimeter) : ℝ≥0 × ProbabilityMeasure BoundaryPoint :=
  ((padded ν).mass,(padded ν).normalize)

theorem massChart_cont : Continuous massChart := by
  apply (FiniteMeasure.continuous_mass.comp padded_cont).prodMk
  exact continuous_iff_continuousAt.mpr fun ν =>
    FiniteMeasure.tendsto_normalize_of_tendsto (padded_cont.tendsto ν) (padded_nonzero ν)

theorem massChart_inducing : IsInducing massChart := by
  apply isInducing_iff_nhds.mpr
  intro ν
  refine le_antisymm (massChart_cont.continuousAt.le_comap) ?_
  let l := comap massChart (𝓝 (massChart ν))
  have h : Tendsto massChart l (𝓝 (massChart ν)) := tendsto_comap
  change Tendsto finite l (𝓝 (finite ν))
  apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
  intro f
  have hT : Tendsto (fun μ => (padded μ).testAgainstNN f) l
      (𝓝 ((padded ν).testAgainstNN f)) := by
    have he (μ : Perimeter) : (padded μ).testAgainstNN f =
        (massChart μ).1 * (massChart μ).2.toFiniteMeasure.testAgainstNN f := by
      conv_lhs => rw [(padded μ).self_eq_mass_smul_normalize,
        FiniteMeasure.smul_testAgainstNN_apply]
      rfl
    simp_rw [he]
    exact ((continuous_fst.tendsto _).comp h).mul
      (((ProbabilityMeasure.continuous_testAgainstNN_eval f).comp continuous_snd).tendsto _ |>.comp h)
  simp_rw [padded_test] at hT
  simpa using hT.sub (tendsto_const_nhds (x := anchor.toFiniteMeasure.testAgainstNN f))

theorem perimeter_countable : SecondCountableTopology Perimeter :=
  massChart_inducing.secondCountableTopology

theorem perimeter_pseudo : PseudoMetrizableSpace Perimeter :=
  massChart_inducing.pseudoMetrizableSpace

end PerimeterTopology

section PerimeterEnsemble

/-! Convergence on Sobolev.DiskPair. The approximating laws are arbitrary.
The normalization is required to be continuous only almost everywhere at
the limit. The original field, random total mass and measure are retained. -/
open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal

open Sobolev UniformEmbedding
attribute [local instance] ModeChange.TranslationTail.boundarySecondCountable
  ModeChange.TranslationTail.boundaryBorel perimeter_countable perimeter_pseudo
local instance countablePair : SecondCountableTopology Boundary :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

abbrev Extended := DiskPair × ProbabilityMeasure BoundaryPoint

def extend (x : DiskPair) : Extended := (x,(finite x.2).normalize)

theorem extend_meas : Measurable extend :=
  measurable_id'.prodMk (measurable_normalize
    (show Continuous (fun x : DiskPair => finite x.2) from continuous_snd))

theorem extend_cont {x : DiskPair} (h : finite x.2 ≠ 0) : ContinuousAt extend x :=
  tendsto_id.prodMk_nhds (FiniteMeasure.tendsto_normalize_of_tendsto
    ((show Continuous (fun y : DiskPair => finite y.2) from continuous_snd).tendsto x) h)

def unitLength (x : Extended) : Perimeter := x.2.toFiniteMeasure

theorem unitLength_cont : Continuous unitLength :=
  ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_snd

theorem unitLength_pos (x : Extended) : finite (unitLength x) ≠ 0 :=
  x.2.toFiniteMeasure_nonzero

theorem unit_samples (x : DiskPair) : iid (unitLength (extend x)) = iid x.2 := by
  rw [iid_eval,iid_eval,draw_eval,draw_eval]
  have he : (finite (unitLength (extend x))).normalize = (finite x.2).normalize :=
    by
      change (finite x.2).normalize.toFiniteMeasure.normalize = _
      simp
  rw [he]

def markedProb (ρ : Ensemble) : ProbabilityMeasure (DiskPair × Points) :=
  ⟨marked ρ.toMeasure,⟨by rw [marked,Measure.compProd_apply_univ,measure_univ]⟩⟩

def project : Extended × Points → DiskPair × Points := Prod.map Prod.fst id

theorem project_cont : Continuous project :=
  (continuous_fst.comp continuous_fst).prodMk continuous_snd

theorem markedProb_eq (ρ : Ensemble) :
    markedProb ρ = (markRecords unitLength_cont unitLength_pos
      (ρ.map extend_meas.aemeasurable)).map project_cont.measurable.aemeasurable := by
  apply Subtype.ext
  change marked ρ.toMeasure = Measure.map project _
  apply Measure.ext_of_lintegral
  intro F hF
  rw [mark_integral _ hF,lintegral_map hF project_cont.measurable]
  have ht : Measurable (fun z : Extended × Points => F (project z)) :=
    hF.comp project_cont.measurable
  rw [records_test _ unitLength_cont unitLength_pos ht,ProbabilityMeasure.toMeasure_map,
    lintegral_map (joint_test unitLength_cont.measurable ht) extend_meas]
  apply lintegral_congr
  intro x
  rw [unit_samples]
  rfl

theorem markedProb_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μ : ι → Ensemble} {ρ : Ensemble} (h : Tendsto μ l (𝓝 ρ))
    (hn : ∀ᵐ x ∂ρ.toMeasure, finite x.2 ≠ 0) :
    Tendsto (fun i => markedProb (μ i)) l (𝓝 (markedProb ρ)) := by
  have he := map_ae_continuous h extend_meas (hn.mono fun _ hx => extend_cont hx)
  have hr := tendsto_records he unitLength_cont unitLength_pos
  simp_rw [markedProb_eq]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hr project_cont

end PerimeterEnsemble

section PerimeterDiskLimit

/-! A joint weak limit with cyclically ordered samples, in the variables
of the paper. In particular, the coupled Gaussian cutoff limit retains
the perimeter, the entire field and all three marks. -/
open MeasureTheory Filter Topology TopologicalSpace Set
open scoped ENNReal

open Sobolev UniformEmbedding MobiusChart
attribute [local instance] perimeter_countable perimeter_pseudo
local instance countableTarget : SecondCountableTopology Boundary :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

def orderedDisk (t : Triple) (ρ : Ensemble) : ProbabilityMeasure (DiskPair × Triple) :=
  (markedProb ρ).map (measurable_id.prodMap (cyclic_meas t)).aemeasurable

theorem orderedDisk_test (t : Triple) (ρ : Ensemble)
    {F : DiskPair × Triple → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂(orderedDisk t ρ).toMeasure) =
      ∫⁻ x, ∫⁻ w, F (x,cyclic t w) ∂iid x.2 ∂ρ.toMeasure := by
  have ht : Measurable (Prod.map (id : DiskPair → DiskPair) (cyclic t)) :=
    measurable_id.prodMap (cyclic_meas t)
  rw [orderedDisk,ProbabilityMeasure.toMeasure_map,lintegral_map hF ht]
  exact mark_integral ρ.toMeasure (hF.comp ht)

theorem orderedDisk_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μ : ι → Ensemble} {ρ : Ensemble} (h : Tendsto μ l (𝓝 ρ)) (t : Triple)
    (hd : ∀ᵐ x ∂ρ.toMeasure, finite x.2 ≠ 0 ∧ NoAtoms (finite x.2).toMeasure) :
    Tendsto (fun i => orderedDisk t (μ i)) l (𝓝 (orderedDisk t ρ)) := by
  have hm := markedProb_limit h (hd.mono fun _ hx => hx.1)
  apply map_ae_continuous hm (measurable_id.prodMap (cyclic_meas t))
  filter_upwards [mark_distinct ρ.toMeasure hd] with z hz
  exact continuous_fst.continuousAt.prodMk_nhds ((cyclic_cont t hz).comp continuous_snd.continuousAt)

theorem good_meas : MeasurableSet {x : DiskPair |
    finite x.2 ≠ 0 ∧ NoAtoms (finite x.2).toMeasure} := by
  let d : DiskPair → ProbabilityMeasure BoundaryPoint := fun x => (finite x.2).normalize
  have hm : Measurable d := measurable_normalize
    (show Continuous (fun x : DiskPair => finite x.2) from continuous_snd)
  let D := {w : BoundaryPoint × BoundaryPoint | w.1 = w.2}
  have hm' : Measurable (fun x => ((d x).toMeasure.prod (d x).toMeasure) D) :=
    (Measure.measurable_coe (isClosed_eq continuous_fst continuous_snd).measurableSet).comp
      (ProbabilityMeasure.measurable_fun_prod.comp (hm.prodMk hm))
  have ha : MeasurableSet {x : DiskPair | finite x.2 ≠ 0} := by
    have hm₀ : Measurable (fun x : DiskPair => (finite x.2).mass) :=
      (FiniteMeasure.continuous_mass.comp
        (show Continuous (fun x : DiskPair => finite x.2) from continuous_snd)).measurable
    simpa only [← FiniteMeasure.mass_nonzero_iff] using
      (hm₀ (measurableSet_singleton 0)).compl
  have he : {x : DiskPair | finite x.2 ≠ 0 ∧ NoAtoms (finite x.2).toMeasure} =
      {x : DiskPair | finite x.2 ≠ 0} ∩ {x | ((d x).toMeasure.prod (d x).toMeasure) D = 0} := by
    ext x
    simp only [mem_setOf_eq,mem_inter_iff]
    apply and_congr_right
    intro hx
    have hd : NoAtoms (d x).toMeasure ↔ ((d x).toMeasure.prod (d x).toMeasure) D = 0 := by
      rw [ChartLimit.noAtoms_iff_two_marks,ae_iff]
      simp [D]
    rw [← hd]
    change NoAtoms (finite x.2).toMeasure ↔ NoAtoms (finite x.2).normalize.toMeasure
    rw [normalized_eval _ hx]
    constructor
    · intro h
      exact ⟨fun z => by simp⟩
    · intro h
      constructor
      intro z
      have h₀ := @measure_singleton _ _ _ h z
      rw [Measure.smul_apply,smul_eq_mul,mul_eq_zero] at h₀
      exact h₀.resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  rw [he]
  exact ha.inter (hm' (measurableSet_singleton 0))

theorem ordered_cutoff_limit (B : SmoothBasis) (σ : Ensemble) (p q : ℝ) (t : Triple)
    (hd : ∀ᵐ x ∂σ.toMeasure, finite x.2 ≠ 0 ∧ NoAtoms (finite x.2).toMeasure) :
    Tendsto (fun n => orderedDisk t (pairLaw B σ n p q)) atTop
      (𝓝 (orderedDisk t (jointLaw B σ q))) := by
  apply orderedDisk_limit (pairLaw_limit B σ p q)
  rw [jointLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  apply (ae_map_iff (continuous_addGaussian q).measurable.aemeasurable good_meas).mpr
  exact Measure.quasiMeasurePreserving_fst.ae hd

end PerimeterDiskLimit

end DiskDet.PerimeterDraw
end

end
