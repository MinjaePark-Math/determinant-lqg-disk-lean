import DiskDet.FullDiskEmbedding
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import DiskDet.DiskChartGroup
import DiskDet.CircleSupport

/-! ## LocalDiskRecovery -/
section
/-! # Removing the Gaussian on the local negative Sobolev space

Recovery here works on local distributions, even when there is no global
Sobolev representative of the harmonic part. The boundary coordinate is
kept in the record. The reconstructed harmonic measure is independent of
the bulk scale and the choice of smooth basis.
-/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization PerimeterDraw Sobolev UniformEmbedding
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] perimeter_countable perimeter_pseudo
open ModeChange NearCritical SequenceLaw TwoCharge
attribute [local instance] ModeChange.TranslationTail.boundarySecondCountable
  ModeChange.TranslationTail.boundaryBorel

open Readout

def bulkCode (B : SmoothBasis) (p : ℝ) (w : LocalDual) : TwoCharge.Seq :=
  fun i => p * localCoefficient (B.e i) w

def residualPair (B : SmoothBasis) (p : ℝ) (x : Pair) : Pair :=
  (x.1 - (1/p) • localCode (field id (bulk B.e) (bulkCode B p x.1)), x.2)

theorem code_meas (B : SmoothBasis) (p : ℝ) : Measurable (bulkCode B p) :=
  measurable_pi_lambda _ fun i => measurable_const.mul (localCoefficient (B.e i)).continuous.measurable

theorem residualPair_meas (B : SmoothBasis) (p : ℝ) : Measurable (residualPair B p) :=
  (measurable_fst.sub (measurable_const.smul (measurable_localCode.comp
    ((measurable_field id (bulk B.e)).comp ((code_meas B p).comp measurable_fst))))).prodMk
      measurable_snd

theorem remove_bulk (B : SmoothBasis) {p : ℝ} (hp : 0 < p)
    {x : Pair} (hx : LocalHarmonic x.1) :
    ∀ᵐ y ∂(gaussianLaw B.e).toMeasure, residualPair B p (addBulk p (x,y)) = x := by
  let V := field id (bulk B.e)
  have hm : Measurable (fun y => residualPair B p (addBulk p (x,y))) :=
    (residualPair_meas B p).comp ((addBulk_meas p).comp measurable_prodMk_left)
  suffices h : ∀ᵐ y ∂(source 1).map V,
      (residualPair B p (addBulk p (x,y))).1 = x.1 from
    h.mono fun _ hy => Prod.ext hy rfl
  apply (ae_map_iff (measurable_field id (bulk B.e)).aemeasurable
    (measurableSet_eq_fun hm.fst measurable_const)).mpr
  have hr := FixedBoundary.recover_bulk _ (bulk_summable _ B.ortho)
    (fun i => coefficient (B.e i)) (probes _ B.ortho).bulk_v (by norm_num : (0:ℝ) < 1)
  filter_upwards [hr] with z hz
  have hc : bulkCode B p (x.1 + (1/p) • localCode (V z)) = z := by
    funext i
    rw [bulkCode,map_add,(localHarmonic_iff _).mp hx,map_smul,localCoefficient_code,
      zero_add,smul_eq_mul,← mul_assoc,one_div,mul_inv_cancel₀ hp.ne',one_mul]
    exact congrFun hz i
  change x.1 + (1/p) • localCode (V z) -
      (1/p) • localCode (V (bulkCode B p (x.1 + (1/p) • localCode (V z)))) = x.1
  rw [hc,add_sub_cancel_right]

theorem remove_test (B : SmoothBasis) {p : ℝ} (hp : 0 < p) {x : Pair}
    (hx : LocalHarmonic x.1) (F : Pair → ℝ≥0∞) :
    (∫⁻ y, F (residualPair B p (addBulk p (x,y))) ∂(gaussianLaw B.e).toMeasure) = F x := by
  calc
    _ = ∫⁻ _ : H0, F x ∂(gaussianLaw B.e).toMeasure :=
      lintegral_congr_ae ((remove_bulk B hp hx).mono fun _ h => congrArg F h)
    _ = _ := by simp

theorem remove_product (B : SmoothBasis) {p : ℝ} (hp : 0 < p)
    {μ : Measure Pair} (hh : ∀ᵐ x ∂μ, LocalHarmonic x.1) :
    ((μ.prod (gaussianLaw B.e).toMeasure).map (addBulk p)).map (residualPair B p) = μ := by
  apply Measure.ext_of_lintegral
  intro F hf
  have hm : Measurable (fun z => F (residualPair B p (addBulk p z))) :=
    hf.comp ((residualPair_meas B p).comp (addBulk_meas p))
  rw [Measure.map_map (residualPair_meas B p) (addBulk_meas p),
    lintegral_map hf ((residualPair_meas B p).comp (addBulk_meas p))]
  simp only [Function.comp_apply]
  rw [lintegral_prod _ hm.aemeasurable]
  exact lintegral_congr_ae (hh.mono fun _ h => remove_test B hp h F)

theorem shifted_harmonic {b : ℝ} (hb : 0 < b) {J : H0 → Perimeter} (hJ : Measurable J) :
    ∀ᵐ x ∂((constantLaw b).prod (source b)).map (readPair J), LocalHarmonic x.1 := by
  apply (ae_map_iff (readPair_meas hJ).aemeasurable
    (isClosed_localHarmonic.preimage continuous_fst).measurableSet).mpr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (weakHarmonic_series hb)] with z hz
  exact (localHarmonic_code _).mpr (hz.add (weakHarmonic_one.smul z.1))

theorem remove_disk (t : Triple) (B : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {J : H0 → Perimeter} (hJ : Measurable J) :
    ((diskLaw B p b).map (fullPair B J)).map (residualPair B p) =
      ((constantLaw b).prod (source b)).map (readPair J) := by
  rw [← restore_disk B hp hb t hJ,left_marginal]
  exact remove_product B hp (shifted_harmonic hb hJ)

theorem length_harmonic (β L : ℝ) {ν : ProbabilityMeasure Chart}
    (h : ∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1) :
    ∀ᵐ x ∂(atLength β L ν).toMeasure, LocalHarmonic x.1 := by
  rw [atLength_eval]
  apply (ae_map_iff (put_meas β L).aemeasurable
    (isClosed_localHarmonic.preimage continuous_fst).measurableSet).mpr
  filter_upwards [h] with z hz f
  have h1 := (localHarmonic_code _).mpr weakHarmonic_one
  change localRead (negativeLap f) ((1 / boundaryCharge β) •
    (z.1 + (2/β * Real.log L) • localCode oneImage)) = 0
  rw [map_smul,map_add,hz f,map_smul,h1 f,smul_zero,add_zero,smul_zero]

theorem remove_chart (t g : Triple) (B : SmoothBasis) {p : ℝ} (hp : 0 < p)
    (β L : ℝ) {ν : ProbabilityMeasure Chart} (h : ∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1)
    {F : Pair → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, F (residualPair B p (reembed t g x).1) ∂fullAt B p β L ν) =
      ∫⁻ x, F (viewPair t (fieldView (weyl t)) x g) ∂(atLength β L ν).toMeasure := by
  let G : State → ℝ≥0∞ := fun s => F (residualPair B p s.1)
  have hg : Measurable G := hf.comp ((residualPair_meas B p).comp measurable_fst)
  refine (move_bulk t g B B p (atLength β L ν) hg).symm.trans ?_
  apply lintegral_congr_ae
  filter_upwards [length_harmonic β L h] with x hx
  exact remove_test B hp (x := (reembed t g x).1) (weyl_harmonic t x.1 g hx) F

/-- The ordinary joint identity at one fixed bulk charge, before marking.
No harmonic version or identity at other charges is part of this premise. -/
def OneCharge (t : Triple) (B : SmoothBasis) (p β C : ℝ) (ν : ProbabilityMeasure Chart)
    (J : H0 → Perimeter) : Prop :=
  ∀ F : Pair → ℝ≥0∞, Measurable F →
    (∫⁻ w, F (fullPair B J w) ∂diskLaw B p (boundaryCharge β)) =
      ∫⁻ L, ∫⁻ g, ∫⁻ x, F (reembed t g x).1 ∂fullAt B p β L ν
        ∂imageHaar t ∂perimeterLaw C (1 + 2 * boundaryCharge β / β)

/-- Extract the unmarked harmonic identity from the ordinary joint law.
Measurability of the inverse operation is on LocalDual. -/
theorem ordinary_harmonic (t : Triple) (B : SmoothBasis) {p β C : ℝ}
    (hp : 0 < p) (hb : 0 < β) {ν : ProbabilityMeasure Chart}
    (hh : ∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1)
    {J : H0 → Perimeter} (hJ : Measurable J) (he : OneCharge t B p β C ν J) :
    Unmarked t (fieldView (weyl t)) (disksAt β ν)
      (((constantLaw (boundaryCharge β)).prod (source (boundaryCharge β))).map
        (readPair J)) C (2 + 4/β^2) := by
  intro F hf
  have hm : Measurable (fullPair B J) :=
    measurable_localCode.prodMk (hJ.comp (measurable_extractHarmonic B.e))
  have hG : Measurable (fun x => F (residualPair B p x)) := hf.comp (residualPair_meas B p)
  rw [← remove_disk t B hp (charge_positive hb) hJ,lintegral_map hf (residualPair_meas B p),
    lintegral_map hG hm,he _ hG,
    perimeter_exponent hb (show boundaryCharge β = 2 / β + β / 2 from rfl)]
  apply lintegral_congr
  intro L
  have hv : Measurable (fun z : Pair × Triple => F (viewPair t (fieldView (weyl t)) z.1 z.2)) :=
    hf.comp (view_meas t (fieldView_meas (weyl_meas t)))
  refine Eq.trans ?_ (lintegral_lintegral_swap hv.aemeasurable).symm
  apply lintegral_congr
  intro g
  exact remove_chart t g B hp β L hh hf

theorem all_from_one (t : Triple) (B : SmoothBasis) {p β C : ℝ}
    (hp : 0 < p) (hb : 0 < β) {ν : ProbabilityMeasure Chart}
    (hh : ∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1)
    (hd : ∀ᵐ z ∂ν.toMeasure, NoAtoms z.2.toMeasure)
    {J : H0 → Perimeter} (hJ : Measurable J) (he : OneCharge t B p β C ν J) :
    MarkedFormula t β C (representative t (weyl_meas t) β ν) J ∧
    JointFormula t β C (representative t (weyl_meas t) β ν) J := by
  have hm := subcritical_full t hb hd hJ (ordinary_harmonic t B hp hb hh hJ he)
  exact ⟨hm,forget_marks hm⟩

end DiskDet.TripleAction

end
end

/-! ## DiskOrbitLaw -/
section
/-! # The orbit space of local Weyl fields

The quotient carries the final measurable structure. We use a section
only inside the Haar integral and prove measurability after integration.
-/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization PerimeterDraw Sobolev UniformEmbedding
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] perimeter_countable perimeter_pseudo
open ModeChange NearCritical SequenceLaw TwoCharge
attribute [local instance] ModeChange.TranslationTail.boundarySecondCountable
  ModeChange.TranslationTail.boundaryBorel

def change (t : Triple) (w : LocalDual) (g : Triple) := weyl t (w,g)

theorem change_meas (t : Triple) : Measurable (Function.uncurry (change t)) := weyl_meas t

theorem change_id (t : Triple) (w : LocalDual) : change t w t = w := by
  have he : localCode (logField t t) = 0 := by
    apply dual_ext
    intro f
    rw [localRead_code,logField_read,map_zero]
    have hx : EqOn (fun x => logTerm t t x * f.val x) (fun _ => 0) D := by
      intro x h
      have hi : normalize t t =ᶠ[𝓝 x] id := by
        filter_upwards [Metric.isOpen_ball.mem_nhds h] with z hz
        exact same t (mem_ball_zero_iff.mp hz).le
      simp [logTerm,hi.deriv_eq]
    rw [setIntegral_congr_fun measurableSet_ball hx,integral_zero]
  change pull t t w + localCode (logField t t) = w
  rw [pull_self,he,add_zero]

theorem change_comp (t : Triple) (w : LocalDual) (g k : Triple) :
    change t (change t w g) k = change t w (act t g k) :=
  weyl_action t w g k

theorem change_inv (t : Triple) (w : LocalDual) (g : Triple) :
    change t (change t w g) (pre t t g) = w := by
  rw [change_comp,pre,act_inv,change_id]

def sameDisk (t : Triple) : Setoid LocalDual where
  r w v := ∃ g, change t w g = v
  iseqv := {
    refl := fun w => ⟨t,change_id t w⟩
    symm := by
      rintro w _ ⟨g,rfl⟩
      exact ⟨pre t t g, change_inv t w g⟩
    trans := by
      rintro w _ _ ⟨g,rfl⟩ ⟨k,rfl⟩
      exact ⟨act t g k,(change_comp t w g k).symm⟩ }

abbrev Surface (t : Triple) := Quotient (sameDisk t)
def forget (t : Triple) : LocalDual → Surface t := Quotient.mk (sameDisk t)
def chartOf (t : Triple) : Surface t → LocalDual := Quotient.out

theorem forget_meas (t : Triple) : Measurable (forget t) := measurable_quotient_mk''

theorem forget_change (t : Triple) (w : LocalDual) (g : Triple) :
    forget t (change t w g) = forget t w :=
  (Quotient.sound (s := sameDisk t) (show (sameDisk t).r w (change t w g) from ⟨g,rfl⟩)).symm

theorem forget_chart (t : Triple) (d : Surface t) : forget t (chartOf t d) = d :=
  Quotient.out_eq d

theorem forget_chart_change (t : Triple) (d : Surface t) (g : Triple) :
    forget t (change t (chartOf t d) g) = d := by rw [forget_change,forget_chart]

theorem orbit_chart (t : Triple) {f : LocalDual → ℝ≥0∞} (hf : Measurable f) (w : LocalDual) :
    orbit (imageHaar t) (change t) f (chartOf t (forget t w)) =
      orbit (imageHaar t) (change t) f w := by
  letI := groupAt t
  obtain ⟨g,hg⟩ : ∃ g, change t w g = chartOf t (forget t w) :=
    Quotient.exact (forget_chart t (forget t w)).symm
  rw [← hg]
  exact orbit_invariant (left_preserving t t) (change_meas t) (change_comp t) hf w g

theorem surface_meas (t : Triple) {f : LocalDual → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun d => orbit (imageHaar t) (change t) f (chartOf t d)) := by
  apply measurable_from_quotient.mpr
  change Measurable (fun w => orbit (imageHaar t) (change t) f (chartOf t (forget t w)))
  simp_rw [orbit_chart t hf]
  exact measurable_orbit (change_meas t) hf

def localLaw (B : SmoothBasis) (p b : ℝ) := (diskLaw B p b).map localCode

theorem local_sigma (B : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    SigmaFinite (localLaw B p b) := by
  letI : SigmaFinite (diskLaw B p b) := sigmaFinite_liouville (probes _ B.ortho)
    (bulk_summable _ B.ortho) harmonic_summable hp hb
  exact (measurable_localCode.measurableEmbedding localCode_injective).sigmaFinite_map

def uniformDisk (t : Triple) (L : Measure LocalDual) (δ : Measure (Surface t)) : Prop :=
  Uniform L (imageHaar t) (change t) δ (chartOf t)

theorem disk_unique (t : Triple) {L : Measure LocalDual} [SigmaFinite L]
    {δ δ' : Measure (Surface t)} (h : uniformDisk t L δ) (h' : uniformDisk t L δ') :
    δ = δ' := by
  letI := groupAt t
  exact uniform_unique (left_preserving t t) (change_meas t) (change_comp t) h h'
    (forget t) (forget_meas t) (forget_chart_change t) (fun d => ⟨t,(change_id t _).symm⟩)

theorem disk_sigma (t : Triple) {L : Measure LocalDual} [SigmaFinite L]
    {δ : Measure (Surface t)} (h : uniformDisk t L δ) : SigmaFinite δ :=
  uniform_sigmaFinite (change_meas t) h (forget t) (forget_meas t) (forget_chart_change t)

def surfaceLaw (t : Triple) (A : SmoothBasis) (p β : ℝ) (ν : ProbabilityMeasure Chart)
    (L : ℝ) : Measure (Surface t) :=
  (fullAt A p β L ν).map (fun x => forget t x.1)

theorem prod_right_meas {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) [SFinite μ] : Measurable (fun ρ : Measure X => ρ.prod μ) := by
  simp only [Measure.prod]
  exact Measure.measurable_bind' Measurable.map_prodMk_left

theorem fullAt_meas (A : SmoothBasis) (p β : ℝ) (ν : ProbabilityMeasure Chart) :
    Measurable (fun L => fullAt A p β L ν) := by
  have h : Measurable (fun L => (atLength β L ν).toMeasure) :=
    measurable_subtype_coe.comp (disksAt_meas β ν)
  exact (Measure.measurable_map _ (addBulk_meas p)).comp
    ((prod_right_meas (gaussianLaw A.e).toMeasure).comp h)

def projectDisk (t : Triple) (x : Pair) := forget t x.1
theorem projectDisk_meas (t : Triple) : Measurable (projectDisk t) :=
  (forget_meas t).comp measurable_fst

theorem surfaceLaw_meas (t : Triple) (A : SmoothBasis) (p β : ℝ)
    (ν : ProbabilityMeasure Chart) : Measurable (surfaceLaw t A p β ν) :=
  (Measure.measurable_map _ (projectDisk_meas t)).comp (fullAt_meas A p β ν)

theorem surface_integral (t : Triple) (μ : Measure Pair) [SFinite μ]
    {f : LocalDual → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ g, ∫⁻ x, f (change t x.1 g) ∂μ ∂imageHaar t) =
      ∫⁻ d, orbit (imageHaar t) (change t) f (chartOf t d) ∂μ.map (projectDisk t) := by
  have hp : Measurable (fun z : Pair × Triple => (z.1.1,z.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hc := (change_meas t).comp hp
  have hg : Measurable (fun z : Pair × Triple => f (change t z.1.1 z.2)) := hf.comp hc
  rw [lintegral_map (surface_meas t hf) (projectDisk_meas t)]
  refine (lintegral_lintegral_swap hg.aemeasurable).symm.trans ?_
  exact lintegral_congr fun x => (orbit_chart t hf x.1).symm

theorem perimeter_surface (t : Triple) (B A : SmoothBasis) {p β C : ℝ} (hp : 0 < p)
    {ν : ProbabilityMeasure Chart} {J : H0 → Perimeter} (h : JointFormula t β C ν J) :
    PerimeterFormula (localLaw B p (boundaryCharge β)) (imageHaar t) (change t)
      (chartOf t) (surfaceLaw t A p β ν) (boundaryCharge β) β C := by
  intro f hf
  refine ⟨surface_meas t hf,?_⟩
  rw [localLaw,lintegral_map hf measurable_localCode]
  have hh := h B A p hp (fun x => f x.1) (hf.comp measurable_fst)
  exact hh.trans (lintegral_congr fun L => surface_integral t (fullAt A p β L ν) hf)

theorem perimeter_mixture (t : Triple) (B A : SmoothBasis) {p β C : ℝ}
    (hp : 0 < p) (hb : 0 < β)
    {ν : ProbabilityMeasure Chart} {J : H0 → Perimeter} (h : JointFormula t β C ν J) :
    uniformDisk t (localLaw B p (boundaryCharge β))
      ((perimeterLaw C (2 + 4/β^2)).bind (surfaceLaw t A p β ν)) :=
  (perimeter_surface t B A hp h).uniform (surfaceLaw_meas t A p β ν) hb rfl

theorem unique_mixture (t : Triple) (B A : SmoothBasis) {p β C : ℝ}
    (hp : 0 < p) (hb : 0 < β)
    {ν : ProbabilityMeasure Chart} {J : H0 → Perimeter} (h : JointFormula t β C ν J) :
    let δ := (perimeterLaw C (2 + 4/β^2)).bind (surfaceLaw t A p β ν)
    SigmaFinite δ ∧ uniformDisk t (localLaw B p (boundaryCharge β)) δ ∧
      ∀ δ', uniformDisk t (localLaw B p (boundaryCharge β)) δ' → δ' = δ := by
  letI := local_sigma B hp (charge_positive hb)
  have hu := perimeter_mixture t B A hp hb h
  exact ⟨disk_sigma t hu,hu,fun _ h' => disk_unique t h' hu⟩

end DiskDet.TripleAction

end
end

/-! ## PathDetermination -/
section
/-! # Determination by coordinate laws for sigma-finite random fields

One coordinate supplies a finite exhaustion. Lusin separation then
transfers equality through observations that determine the outputs
on a common conull set, without assuming a measurable inverse.
-/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization PerimeterDraw Sobolev UniformEmbedding
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] perimeter_countable perimeter_pseudo
open ModeChange NearCritical SequenceLaw TwoCharge
attribute [local instance] ModeChange.TranslationTail.boundarySecondCountable
  ModeChange.TranslationTail.boundaryBorel


theorem sequence_ext (μ ν : Measure (ℕ → ℝ))
    (he : ∀ I : Finset ℕ, μ.map (I.restrict (π := fun _ => ℝ)) =
      ν.map (I.restrict (π := fun _ => ℝ)))
    (hf : ∀ n : ℕ, μ {x | |x 0| ≤ n} ≠ ∞) : μ = ν := by
  let C := measurableCylinders (fun _ : ℕ => ℝ)
  apply Measure.ext_of_generateFrom_of_iUnion C (fun n : ℕ => {x | |x 0| ≤ n})
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders _ _ hf
  · intro A hA
    obtain ⟨I,S,hS,rfl⟩ := (mem_measurableCylinders _).mp hA
    have hm : Measurable (I.restrict (π := fun _ => ℝ)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    rw [cylinder,← Measure.map_apply hm hS,he,Measure.map_apply hm hS]
  · apply eq_univ_of_forall
    intro x
    obtain ⟨n,h⟩ := exists_nat_ge |x 0|
    exact mem_iUnion.mpr ⟨n,h⟩
  · intro n
    let I : Finset ℕ := {0}
    let i : I := ⟨0,by simp [I]⟩
    exact cylinder_mem_measurableCylinders (α := fun _ : ℕ => ℝ) I
      {x | |x i| ≤ n} (measurableSet_le (measurable_pi_apply i).abs measurable_const)

variable {Ω E : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {f g : Ω → ℕ → ℝ} {X Y : Ω → E} {A : Set Ω}

theorem obs_le (hf : Measurable f) (hg : Measurable g)
    (hx : Measurable X) (hy : Measurable Y) (he : P.map f = P.map g)
    (ha : MeasurableSet A) (hp : ∀ᵐ x ∂P, x ∈ A)
    (hc : ∀ x ∈ A, ∀ y ∈ A, f x = g y → X x = Y y)
    {s : Set E} (hs : MeasurableSet s) : P.map X s ≤ P.map Y s := by
  have h : Disjoint (f '' (A ∩ X ⁻¹' s)) (g '' (A ∩ Y ⁻¹' sᶜ)) := by
    rw [disjoint_left]
    rintro _ ⟨x,⟨h₁,h₂⟩,rfl⟩ ⟨y,⟨h₃,h₄⟩,h₅⟩
    exact h₄ ((hc x h₁ y h₃ h₅.symm) ▸ (show X x ∈ s from h₂) : Y y ∈ s)
  obtain ⟨U,hu,hd,hm⟩ := ((ha.inter (hx hs)).analyticSet_image hf).measurablySeparable
    ((ha.inter (hy hs.compl)).analyticSet_image hg) h
  rw [Measure.map_apply hx hs,Measure.map_apply hy hs]
  calc
    _ ≤ P (f ⁻¹' U) := by
      apply measure_mono_ae
      filter_upwards [hp] with x h₁ h₂ using hu ⟨x,⟨h₁,h₂⟩,rfl⟩
    _ = P (g ⁻¹' U) := by rw [← Measure.map_apply hf hm,he,Measure.map_apply hg hm]
    _ ≤ _ := by
      apply measure_mono_ae
      filter_upwards [hp] with y h₁ h₂
      by_contra hn
      exact disjoint_left.mp hd ⟨y,⟨h₁,hn⟩,rfl⟩ h₂

theorem obs_equal (hf : Measurable f) (hg : Measurable g)
    (hx : Measurable X) (hy : Measurable Y) (he : P.map f = P.map g)
    (hp : ∀ᵐ x ∂P, x ∈ A) (hc : ∀ x ∈ A, ∀ y ∈ A, f x = g y → X x = Y y) :
    P.map X = P.map Y := by
  obtain ⟨N,hn,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have hv : ∀ᵐ x ∂P, x ∈ Nᶜ := ae_iff.mpr (by simpa using hz)
  have hi : Nᶜ ⊆ A := fun _ h => Classical.byContradiction fun hh => h (hn hh)
  apply Measure.ext
  intro s hs
  exact le_antisymm
    (obs_le hf hg hx hy he hm.compl hv (fun x h y k => hc x (hi h) y (hi k)) hs)
    (obs_le hg hf hy hx he.symm hm.compl hv
      (fun y k x h e => (hc x (hi h) y (hi k) e.symm).symm) hs)
end DiskDet.TripleAction

end
end

/-! ## InteriorTilt -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStd : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountTilt : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! A tilt by a single interior value shifts all observations, including
countably many simultaneous barrier tests, by the covariance kernel. -/

def obs (z : ℂ) (x : Ω) := Readout.field id (fun j => mode j z) x

theorem obs_meas (z : ℂ) : Measurable (obs z) := Readout.measurable_field _ _

theorem obs_eq {x : Ω} (hx : x ∉ exceptional) {z : ℂ} (hz : ‖z‖ < 1) :
    obs z x = field x z := by
  have he : Summable (fun j => x j ^ 2 * ‖planeMode j‖ ^ 2) := by
    by_contra h
    exact hx (subset_toMeasurable Pstd _ h)
  exact ((field_locally he).hasSum (mem_ball_zero_iff.mpr hz)).tendsto_sum_nat.limUnder_eq

theorem obs_pair {ι : Type*} [Fintype ι] (z : ι → ℂ) (hz : ∀ i, ‖z i‖ < 1)
    {w : ℂ} (hw : ‖w‖ < 1) :
    HalfPlane.GaussianPair Pstd (fun x i => obs (z i) x)
      (obs w) (fun i => -K (z i) w) (K w w) := by
  classical
  intro L
  let e := fun i : ι => fun k : ι => if i = k then (1 : ℝ) else 0
  let b := fun i => L (e i)
  have he (v : ι → ℝ) : L v = ∑ i, b i * v i := by
    have hv : ∑ i, v i • e i = v := by
      funext k
      simp [Finset.sum_apply,e,mul_ite]
    have hs := congrArg L hv
    rw [map_sum] at hs
    simpa only [b,map_smul,smul_eq_mul,mul_comm] using hs.symm
  refine ⟨∑ i, ∑ j, b i * b j * K (z i) (z j),?_⟩
  intro t s
  let c : ι ⊕ Unit → ℝ := Sum.elim (fun i => t*b i) (fun _ => s)
  let p : ι ⊕ Unit → ℂ := Sum.elim z (fun _ => w)
  have hp : ∀ i, ‖p i‖ < 1 := by
    rintro (i|i)
    · exact hz i
    · exact hw
  let v := ∑ i, ∑ k, c i * c k * K (p i) (p k)
  have hv : 0 ≤ v :=
    ge_of_tendsto (linear_variance Finset.univ c p (fun i _ => hp i)).tendsto_sum_nat
      (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨v.toNNReal,?_,?_⟩
  · refine Eq.trans (Measure.map_congr ?_) (field_linear_gaussian Finset.univ c p (fun i _ => hp i))
    filter_upwards [regular_ae] with x hx
    simp only [he,c,p,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
      Finset.mul_sum,← mul_assoc,obs_eq hx hw,fun i => obs_eq hx (hz i)]
  · have hsym (i : ι) : K w (z i) = K (z i) w := kernel_symm (z i) w
    rw [Real.coe_toNNReal _ hv,he]
    simp only [v,c,p,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
      hsym,Finset.sum_add_distrib,Finset.mul_sum]
    have h₁ : ∑ i, ∑ j, t * b i * (t * b j) * K (z i) (z j) =
        ∑ i, ∑ j, t ^ 2 * (b i * b j * K (z i) (z j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h₁]
    have h₂ (i : ι) : t * b i * s * K (z i) w + s * (t * b i) * K (z i) w =
        -(2 * t * s * (b i * -K (z i) w)) := by ring
    have h₃ := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = _) (fun i _ => h₂ i)
    rw [Finset.sum_add_distrib,Finset.sum_neg_distrib] at h₃
    linear_combination h₃

def bias (a : ℝ) (w : ℂ) (x : Ω) := HalfPlane.tilt (a/2) (K w w) (obs w x)

theorem bias_meas (a : ℝ) (w : ℂ) : Measurable (bias a w) := by
  have h := obs_meas w
  unfold bias HalfPlane.tilt
  fun_prop

theorem finite_tilt {ι : Type*} [Fintype ι] (z : ι → ℂ) (hz : ∀ i, ‖z i‖ < 1)
    {w : ℂ} (hw : ‖w‖ < 1) (a : ℝ) :
    ((Pstd).withDensity (bias a w)).map (fun x i => obs (z i) x - a/2 * K (z i) w) =
      (Pstd).map (fun x i => obs (z i) x) := by
  simpa only [Pi.add_def,Pi.smul_def,smul_eq_mul,mul_neg,← sub_eq_add_neg]
    using HalfPlane.cancel_shift (obs_pair z hz hw)
      (measurable_pi_lambda _ fun _ => obs_meas _) (obs_meas w) (a/2)

theorem process_tilt {ι : Type*} (z : ι → ℂ) (hz : ∀ i, ‖z i‖ < 1)
    {w : ℂ} (hw : ‖w‖ < 1) (a : ℝ) :
    ((Pstd).withDensity (bias a w)).map (fun x i => obs (z i) x - a/2 * K (z i) w) =
      (Pstd).map (fun x i => obs (z i) x) := by
  let M := (Pstd).map (fun x i => obs (z i) x)
  let P := fun J : Finset ι => M.map (J.restrict (π := fun _ => ℝ))
  refine IsProjectiveLimit.unique (P := P) ?_ (show IsProjectiveLimit M P from fun _ => rfl)
  intro J
  have hJ : Measurable (J.restrict (π := fun _ => ℝ)) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  unfold P M
  rw [Measure.map_map hJ (measurable_pi_lambda _ fun _ => (obs_meas _).sub measurable_const),
      Measure.map_map hJ (measurable_pi_lambda _ fun _ => obs_meas _)]
  exact finite_tilt (fun j : J => z j) (fun j => hz j) hw a

theorem tilt_test {ι : Type*} (z : ι → ℂ) (hz : ∀ i, ‖z i‖ < 1)
    {w : ℂ} (hw : ‖w‖ < 1) (a : ℝ) {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, bias a w x * F (fun i => obs (z i) x) ∂Pstd) =
      (∫⁻ x, F (fun i => obs (z i) x + a/2 * K (z i) w) ∂Pstd) := by
  let g := fun y : ι → ℝ => F (fun i => y i + a/2 * K (z i) w)
  have hg : Measurable g := hF.comp (measurable_pi_lambda _ fun _ =>
    (measurable_pi_apply _).add measurable_const)
  have h := congrArg (fun μ => ∫⁻ y, g y ∂μ) (process_tilt z hz hw a)
  dsimp only at h
  rw [lintegral_map hg (measurable_pi_lambda _ fun _ => (obs_meas _).sub measurable_const),
    lintegral_map hg (measurable_pi_lambda _ fun _ => obs_meas _),
    lintegral_withDensity_eq_lintegral_mul _ (bias_meas a w)
      (g := fun x => g (fun i => obs (z i) x - a/2 * K (z i) w))
      (hg.comp (measurable_pi_lambda _ fun _ => (obs_meas _).sub measurable_const))] at h
  simpa only [g,Pi.mul_apply,sub_add_cancel] using h

end DiskDet.TripleAction

end
end

/-! ## CircleProcessLaw -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdInteriorTilt : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountInteriorTilt : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! A process comparison for real-valued observations on a fixed circle,
and the rotation invariance needed to average a single insertion. -/

open CircleSupport Real
variable {X₀ E : Type*} [MeasurableSpace X₀] [StandardBorelSpace X₀] [MeasurableSpace E]
    {P Q : Measure X₀} {f g : X₀ → ℕ → ℝ} {X Y : X₀ → E} {A : Set X₀}

theorem process_le (hf : Measurable f) (hg : Measurable g)
    (hx : Measurable X) (hy : Measurable Y) (he : P.map f = Q.map g)
    (ha : MeasurableSet A) (hp : ∀ᵐ x ∂P, x ∈ A)
    (hq : ∀ᵐ x ∂Q, x ∈ A)
    (hc : ∀ x ∈ A, ∀ y ∈ A, f x = g y → X x = Y y)
    {s : Set E} (hs : MeasurableSet s) : P.map X s ≤ Q.map Y s := by
  have h : Disjoint (f '' (A ∩ X ⁻¹' s)) (g '' (A ∩ Y ⁻¹' sᶜ)) := by
    rw [disjoint_left]
    rintro _ ⟨x,⟨h₁,h₂⟩,rfl⟩ ⟨y,⟨h₃,h₄⟩,h₅⟩
    exact h₄ ((hc x h₁ y h₃ h₅.symm) ▸ (show X x ∈ s from h₂) : Y y ∈ s)
  obtain ⟨U,hu,hd,hm⟩ := ((ha.inter (hx hs)).analyticSet_image hf).measurablySeparable
    ((ha.inter (hy hs.compl)).analyticSet_image hg) h
  rw [Measure.map_apply hx hs,Measure.map_apply hy hs]
  calc
    _ ≤ P (f ⁻¹' U) := by
      apply measure_mono_ae
      filter_upwards [hp] with x h₁ h₂ using hu ⟨x,⟨h₁,h₂⟩,rfl⟩
    _ = Q (g ⁻¹' U) := by rw [← Measure.map_apply hf hm,he,Measure.map_apply hg hm]
    _ ≤ _ := by
      apply measure_mono_ae
      filter_upwards [hq] with y h₁ h₂
      by_contra hn
      exact disjoint_left.mp hd ⟨y,⟨h₁,hn⟩,rfl⟩ h₂


theorem process_equal (hf : Measurable f) (hg : Measurable g)
    (hx : Measurable X) (hy : Measurable Y) (he : P.map f = Q.map g)
    (ha : MeasurableSet A) (hp : ∀ᵐ x ∂P, x ∈ A) (hq : ∀ᵐ x ∂Q, x ∈ A)
    (hc : ∀ x ∈ A, ∀ y ∈ A, f x = g y → X x = Y y) :
    P.map X = Q.map Y := by
  ext1 s hs
  exact le_antisymm (process_le hf hg hx hy he ha hp hq hc hs)
    (process_le hg hf hy hx he.symm ha hq hp (fun y k x l e => (hc x l y k e.symm).symm) hs)

theorem circle_integral_rotate (u : B) {f : B → ℝ} (hf : Continuous f) :
    (∫ z, f (rotate u z) ∂mCircle) = ∫ z, f z ∂mCircle := by
  have hp : Function.Periodic (fun t => f (point t)) (2*π) := by
    intro x
    have he : (point (x + 2 * π)).val = (point x).val := by
      simpa [circleMap, point] using periodic_circleMap 0 1 x
    exact congrArg f (Subtype.ext he)
  have he (t : ℝ) : rotate u (point t) = point (t + u.val.arg) := by
    apply Subtype.ext
    have hu : (point u.val.arg).val = u.val := by
      simpa [point, u.property] using Complex.norm_mul_exp_arg_mul_I u.val
    change u.val * (point t).val = _
    conv_lhs => rw [← hu,mul_comm]
    simp only [point,Complex.ofReal_add,add_mul,Complex.exp_add]
  have hle : -π ≤ π := by linarith [pi_pos]
  have hg : Continuous (fun z => f (rotate u z)) := hf.comp (continuous_rotate u)
  rw [mCircle, integral_smul_measure,integral_smul_measure,arc,
    integral_map measurable_point.aemeasurable
      hg.aestronglyMeasurable,
    integral_map measurable_point.aemeasurable hf.aestronglyMeasurable]
  congr 1
  simp only [he]
  rw [← intervalIntegral.integral_of_le hle,← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_comp_add_right (fun t => f (point t))]
  simpa only [show -π + 2*π = π by ring, show -π + u.val.arg + 2*π = π + u.val.arg by ring]
    using (hp.intervalIntegral_add_eq (-π) (-π + u.val.arg)).symm


theorem process_rotate (u : B) (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ < 1) :
    (Pstd).map (fun x i => obs (u.val*z i) x) =
      (Pstd).map (fun x i => obs (z i) x) := by
  apply sequence_ext
  · intro J
    have hm : Measurable (J.restrict («π» := fun _ => ℝ)) :=
      measurable_pi_lambda _ fun _ => measurable_pi_apply _
    rw [Measure.map_map hm (measurable_pi_lambda _ fun _ => obs_meas _),
      Measure.map_map hm (measurable_pi_lambda _ fun _ => obs_meas _)]
    refine (Measure.map_congr ?_).trans ((pullback_law u.property (by simp : ‖(0:ℂ)‖ < 1)
      (fun i : J => z i) (fun i => hz i)).trans (Measure.map_congr ?_))
    · filter_upwards [regular_ae] with x hx
      funext i
      change obs (u.val*z i) x = pullback u.val 0 x (z i)
      rw [obs_eq hx (by rw [norm_mul,u.property,one_mul];exact hz _)]
      simp [pullback,automorphism,field_zero]
    · filter_upwards [regular_ae] with x hx
      funext i
      exact (obs_eq hx (hz i)).symm
  · intro n
    exact measure_ne_top _ _

end DiskDet.TripleAction

end
end
