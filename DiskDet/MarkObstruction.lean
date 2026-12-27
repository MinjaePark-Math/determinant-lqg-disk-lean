import DiskDet.PalmChartSupport
import DiskDet.DiskInsertionField
import DiskDet.FullDiskEmbedding
import Mathlib.MeasureTheory.Group.ModularCharacter
import DiskDet.FullFieldFinite
import DiskDet.CircleProcessLaw
import DiskDet.RadialCircleChaos

/-! ## PalmLocalForm -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmLocalForm : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLocalForm : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLocalForm : Nonempty B := ⟨unitMark⟩
local instance probPalmLocalForm : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

/-! A local distribution represented by a genuine harmonic function. -/
open Sobolev InnerProductSpace

structure HarmonicForm (u : LocalDual) (f : ℂ → ℝ) : Prop where
  harmonic : HarmonicOnNhd f D
  read : ∀ t : Test, localRead t u = ∫ z in D, f z * t.val z

variable {u v : LocalDual} {f g : ℂ → ℝ}

theorem HarmonicForm.cont (h : HarmonicForm u f) : ContinuousOn f D :=
  fun z hz => (h.harmonic z hz).1.continuousAt.continuousWithinAt

theorem HarmonicForm.add (h : HarmonicForm u f) (k : HarmonicForm v g) :
    HarmonicForm (u + v) (fun z => f z + g z) := by
  refine ⟨h.harmonic.add k.harmonic,?_⟩
  intro t
  rw [map_add,h.read,k.read]
  simp_rw [add_mul]
  exact (integral_add (test_integrable h.cont t) (test_integrable k.cont t)).symm

theorem HarmonicForm.mul (h : HarmonicForm u f) (b : ℝ) :
    HarmonicForm (b • u) (fun z => b * f z) := by
  refine ⟨h.harmonic.const_smul,?_⟩
  intro t
  rw [map_smul,h.read,smul_eq_mul]
  simp_rw [mul_assoc,integral_const_mul]

theorem HarmonicForm.code {y : H0} (hr : Represents y f) (hh : HarmonicOnNhd f D) :
    HarmonicForm (localCode y) f :=
  ⟨hh,fun t => (localRead_code t y).trans (hr t)⟩

theorem form_const (b : ℝ) :
    HarmonicForm (b • localCode oneImage) (fun _ => b) := by
  have hh : HarmonicOnNhd (fun _ : ℂ => b) D := by
    intro z _
    simpa using (show AnalyticAt ℂ (fun _ : ℂ => (b : ℂ)) z from analyticAt_const).harmonicAt_re
  refine ⟨hh,?_⟩
  intro t
  rw [map_smul,localRead_code,oneImage,read_plane,smul_eq_mul]
  simp only [one_mul,integral_const_mul]

theorem form_gaussian {x : Ω} (hx : regularSample x) :
    HarmonicForm (localCode (harmonicDistribution x)) (field x) :=
  HarmonicForm.code hx.2.1 hx.2.2.1

theorem form_insert :
    HarmonicForm (localCode DiskInsertions.logField) (fun z => -Real.log ‖1 - z^3‖) := by
  refine HarmonicForm.code (represents_observe DiskInsertions.logPlane_ae) ?_
  intro z hz
  have hn : 1 - z^3 ≠ 0 := by
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one,norm_pow] at he
    exact (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz) (by decide : (3:ℕ) ≠ 0)).ne he.symm
  have ht := (show AnalyticAt ℂ (fun w : ℂ => 1 - w^3) z by fun_prop).harmonicAt_log_norm hn
  simpa only [Pi.smul_def,smul_eq_mul,neg_one_mul] using ht.const_smul (c := (-1 : ℝ))

theorem form_deriv (t p : Triple) :
    HarmonicForm (localCode (logField t p)) (logTerm t p) := by
  apply HarmonicForm.code (logField_read t p)
  intro z hz
  exact (analytic_closed t p (ball_subset_closedBall hz)).deriv.harmonicAt_log_norm
    (deriv_normalize_ne_zero t p hz)

theorem HarmonicForm.transform (h : HarmonicForm u f) (t p : Triple) :
    HarmonicForm (pull p t u) (fun z => f (MobiusChart.normalize t p z)) := by
  constructor
  · obtain ⟨F,hF,he⟩ := harmonic_is_realOfHolomorphic h.harmonic
    intro z hz
    have hn := analytic_closed t p (ball_subset_closedBall hz)
    have hh := ((hF _ (auto_map t p hz)).comp hn).harmonicAt_re
    refine (harmonicAt_congr_nhds ?_).mp hh
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact he (auto_map t p hw)
  · intro k
    rw [pull_read,h.read,test_change]

theorem HarmonicForm.unique (h : HarmonicForm u f) (k : HarmonicForm v g)
    (he : ∀ i, f (rays i) = g (rays i)) : u = v := by
  have hh := equal_on_rays h.harmonic k.harmonic he
  apply dual_ext
  intro t
  rw [h.read,k.read]
  exact setIntegral_congr_fun measurableSet_ball fun z hz => congrArg (· * t.val z) (hh hz)

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmChartField -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmChartField : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmChartField : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmChartField : Nonempty B := ⟨unitMark⟩
local instance probPalmChartField : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

/-! The re-embedded readings agree with the actual logarithmic insertion
and Weyl action in the local negative Sobolev space. -/
open InnerProductSpace

def insertion (a : ℝ) (x : Ω) (c : ℝ) : LocalDual :=
  localCode (harmonicDistribution x) + c • localCode oneImage +
    a • localCode DiskInsertions.logField

theorem insertion_form (a : ℝ) {x : Ω} (hx : regularSample x) (c : ℝ) :
    HarmonicForm (insertion a x c)
      (fun z => field x z + c + a * -Real.log ‖1 - z^3‖) :=
  ((form_gaussian hx).add (form_const c)).add (form_insert.mul a)

theorem toH_form {v : Ω} (h : recenter v ∈ field_support.choose) :
    ∃ f : ℂ → ℝ, HarmonicForm (localCode (toH v)) f ∧ ∀ i, f (rays i) = v i := by
  obtain ⟨y,hy,he,hr⟩ := field_support.choose_spec.2.2 v h
  refine ⟨fun z => field y z + v 0,?_,?_⟩
  · rw [hr,map_add,map_smul]
    exact (form_gaussian hy).add (form_const (v 0))
  · intro i
    change field y (rays i) + v 0 = _
    rw [← regular_read hy,he,recenter,sub_add_cancel]

theorem normalize_back (g : Triple) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    MobiusChart.normalize target (pre target target g) z = MobiusChart.normalize g target z := by
  rw [← pre_normalize target target _ hz,pre_swap]

theorem derivative_back (g : Triple) {z : ℂ} (hz : ‖z‖ < 1) :
    logTerm target (pre target target g) z = logTerm g target z := by
  have he : MobiusChart.normalize target (pre target target g) =ᶠ[𝓝 z]
      MobiusChart.normalize g target := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    exact normalize_back g (mem_ball_zero_iff.mp hw).le
  rw [logTerm,logTerm,he.deriv_eq]

theorem view_local {a : ℝ} (ha : 0 < a) (g : Triple) {x : Ω} (hx : regularSample x) (c : ℝ)
    (hv : recenter (view a g (x,c)) ∈ field_support.choose) :
    localCode ((1/boundaryCharge a) • toH (view a g (x,c))) =
      weyl target ((1/boundaryCharge a) • insertion a x c,pre target target g) := by
  obtain ⟨f,hf,he⟩ := toH_form hv
  rw [map_smul]
  apply (hf.mul (1/boundaryCharge a)).unique
    ((((insertion_form a hx c).mul (1/boundaryCharge a)).transform target
      (pre target target g)).add (form_deriv target (pre target target g)))
  intro i
  rw [he,view_explicit,normalize_back g (rays_lt i).le,derivative_back g (rays_lt i),
    obs_eq hx.1 (normalize_interior g target (rays_lt i))]
  have hne := (charge_pos ha).ne'
  field_simp

end DiskDet.TripleAction.Palm

end
end

/-! ## DiskHaarSymmetry -/
section
/-! # Right invariance of Haar measure on disk automorphisms

A rotation preserves separation of the three inverse marks. This gives
a compact invariant neighborhood on which its modular factor has to be
one. Any disk automorphism can be composed with a map exchanging zero
and its image. Both the square of that map and the resulting composition
fix zero, reducing the general case to rotations.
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

open Metric

theorem fixes_distance (g t : Triple) (h : normalize g t 0 = 0)
    {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    dist (normalize g t z) (normalize g t w) = dist z w := by
  obtain ⟨u,hu,he⟩ := fixing_zero (differentiableOn_normalize g t)
    (differentiableOn_normalize t g) (auto_map g t) (auto_map t g)
    (fun _ hx => normalize_inverse g t (mem_ball_zero_iff.mp hx).le) h
  have hc := he.of_subset_closure (chart_continuous g t)
    ((continuous_id.mul (continuous_const (y := u))).continuousOn)
    ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
  rw [hc (mem_closedBall_zero_iff.mpr hz.le),hc (mem_closedBall_zero_iff.mpr hw.le)]
  simp only [dist_eq_norm,← sub_mul,norm_mul,hu,mul_one]

theorem spacing_fix (g t : Triple) (h : normalize g t 0 = 0) (r : Triple) :
    spacing (marks (act g t r)) = spacing (marks r) := by
  unfold spacing
  congr 1
  · exact fixes_distance g t h r.property.1 r.property.2.1
  · congr 1
    · exact fixes_distance g t h r.property.1 r.property.2.2.1
    · exact fixes_distance g t h r.property.2.1 r.property.2.2.1

theorem pre_mul (t k g : Triple) :
    pre t t (act t k g) = act g t (pre t t k) := by
  letI := groupAt t
  change (k * g)⁻¹ = act g t (k⁻¹)
  rw [mul_inv_rev]
  exact (act_rebase g t t k⁻¹).symm

theorem rotation_window (t g : Triple) (hg : normalize t g 0 = 0) :
    ∃ K : Set Triple, IsCompact K ∧ K ∈ 𝓝 t ∧ (fun k => act t k g) ⁻¹' K = K := by
  have hi : normalize g t 0 = 0 := by
    have h := normalize_inverse t g (z := 0) (by simp)
    rwa [hg] at h
  have hp := (spacing_pos _).mpr (marks_distinct (pre t t t))
  let d := spacing (marks (pre t t t)) / 2
  let K := (preHomeo t t) ⁻¹' {r | d ≤ spacing (marks r)}
  refine ⟨K,(preHomeo t t).isCompact_preimage.mpr (compact_separated t (half_pos hp)),?_,?_⟩
  · exact (spacing_cont.comp (marks_cont.comp (pre_cont t t))).continuousAt.eventually
      (le_mem_nhds (half_lt_self hp))
  · ext k
    change d ≤ spacing (marks (pre t t (act t k g))) ↔ d ≤ spacing (marks (pre t t k))
    rw [pre_mul,spacing_fix g t hi]

noncomputable def modulus (t g : Triple) : ℝ≥0 :=
  letI := groupAt t
  letI := topological t
  letI := localCompact
  Measure.modularCharacterFun g

theorem right_scale (t g : Triple) :
    (imageHaar t).map (fun k => act t k g) = modulus t g • imageHaar t := by
  letI := groupAt t
  letI := topological t
  letI := localCompact
  exact Measure.map_right_mul_eq_modularCharacterFun_smul Measure.haar g

theorem modulus_comp (t h g : Triple) :
    modulus t (act t h g) = modulus t h * modulus t g := by
  letI := groupAt t
  letI := topological t
  letI := localCompact
  exact Measure.modularCharacterFun_map_mul h g

theorem modulus_rotation (t g : Triple) (hg : normalize t g 0 = 0) :
    modulus t g = 1 := by
  obtain ⟨K,hk,ht,he⟩ := rotation_window t g hg
  have hpos : 0 < imageHaar t K := by
    letI := groupAt t
    letI := topological t
    letI := localCompact
    exact Measure.measure_pos_of_mem_nhds Measure.haar ht
  have hm := congrArg (fun μ : Measure Triple => μ K) (right_scale t g)
  have hf : Measurable (fun k => act t k g) :=
    (continuous_act continuous_const continuous_id continuous_const).measurable
  dsimp only at hm
  rw [Measure.map_apply hf hk.measurableSet,he,Measure.smul_apply] at hm
  apply ENNReal.coe_inj.mp
  apply (ENNReal.mul_left_inj hpos.ne' hk.measure_lt_top.ne).mp
  rw [ENNReal.coe_one,one_mul]
  exact hm.symm

theorem exchange (t : Triple) {a : ℂ} (ha : ‖a‖ < 1) :
    ∃ h, normalize t h 0 = a ∧ normalize t h a = 0 := by
  obtain ⟨p,hp⟩ := translation t ha
  obtain ⟨r,hr⟩ := rotation t (u := -1) (by simp)
  have hz : Inside 0 := by simp [Inside]
  refine ⟨act t p r,?_,?_⟩
  · rw [← compose t p t r hz,← hr 0 hz]
    simp only [zero_mul,← hp 0 hz]
    simp [UniformEmbedding.diskMap]
  · have hn : Inside (-a) := by simpa [Inside] using ha.le
    rw [← compose t p t r ha.le,← hr a ha.le,mul_neg_one,← hp _ hn]
    simp [UniformEmbedding.diskMap]

theorem modulus_one (t g : Triple) : modulus t g = 1 := by
  have hz : Inside 0 := by simp [Inside]
  obtain ⟨h,h0,h1⟩ := exchange t (normalize_interior t g (z := 0) (by simp))
  have hs : normalize t (act t h h) 0 = 0 := by rw [← compose t h t h hz,h0,h1]
  have hm : normalize t (act t h g) 0 = 0 := by rw [← compose t h t g hz,h1]
  have he : modulus t h = 1 := by
    apply (sq_eq_sq₀ (by exact zero_le _) zero_le_one).mp
    rw [sq,← modulus_comp,modulus_rotation t _ hs,one_pow]
  have h' := modulus_rotation t _ hm
  rwa [modulus_comp,he,one_mul] at h'

theorem right_preserving (t g : Triple) :
    MeasurePreserving (fun k => act t k g) (imageHaar t) (imageHaar t) := by
  refine ⟨(continuous_act continuous_const continuous_id continuous_const).measurable,?_⟩
  rw [right_scale,modulus_one,one_smul]

end DiskDet.TripleAction

end
end

/-! ## PalmInverseHaar -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmInverseHaar : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmInverseHaar : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmInverseHaar : Nonempty B := ⟨unitMark⟩
local instance probPalmInverseHaar : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

/-! The integration variable of the Palm identity is the preimage triple. -/
theorem inverse_image_eq (t : Triple) : inverseHaar t = imageHaar t := by
  letI := groupAt t
  letI := topological t
  letI := localCompact
  letI : (imageHaar t).IsHaarMeasure := by unfold imageHaar; infer_instance
  letI : (imageHaar t).IsMulRightInvariant := ⟨fun g => (right_preserving t g).map_eq⟩
  haveI : (inverseHaar t).IsMulLeftInvariant :=
    inferInstanceAs (imageHaar t).inv.IsMulLeftInvariant
  let c : ℝ≥0∞ := Measure.haarScalarFactor (inverseHaar t) (imageHaar t)
  have he : inverseHaar t = c • imageHaar t := by
    refine (Measure.isMulLeftInvariant_eq_smul (inverseHaar t) (imageHaar t)).trans ?_
    ext s
    exact Measure.nnreal_smul_coe_apply _ _ _
  have hi : (inverseHaar t).map (pre t t) = imageHaar t := by
    rw [inverseHaar,Measure.map_map (pre_cont t t).measurable (pre_cont t t).measurable,
      show pre t t ∘ pre t t = id from funext (pre_swap t t),Measure.map_id]
  rw [he,Measure.map_smul,show (imageHaar t).map (pre t t) = inverseHaar t from rfl,
    he,smul_smul] at hi
  let K : PositiveCompacts Triple := Classical.arbitrary _
  have hk : c ^ 2 * imageHaar t K = 1 ^ 2 * imageHaar t K := by
    rw [sq,one_pow,one_mul]
    exact congrArg (fun μ : Measure Triple => μ K) hi
  have hc : c ^ 2 = 1 ^ 2 :=
    (ENNReal.mul_left_inj (Measure.measure_pos_of_nonempty_interior _ K.interior_nonempty).ne'
      K.isCompact.measure_lt_top.ne).mp hk
  have hc' : c = 1 := (ENNReal.pow_right_strictMono two_ne_zero).injective hc
  rw [he,hc',one_smul]

theorem pre_invariant (t : Triple) : MeasurePreserving (pre t t) (imageHaar t) (imageHaar t) :=
  ⟨(pre_cont t t).measurable,inverse_image_eq t⟩

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmUnitChart -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmUnitChart : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmUnitChart : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmUnitChart : Nonempty B := ⟨unitMark⟩
local instance probPalmUnitChart : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

open NearCritical
/-! Unit chart at the cube roots. Its mass bias, random constant and length
all come from the same inserted Gaussian sample. -/
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def unitChart (x : Ω) : Chart :=
  (insertion a x (shift a (markedMass ha hb x) 1),asRim (sub_unit ha hb x))

theorem unitChart_meas : Measurable (unitChart ha hb) := by
  have hs : Measurable (fun x => shift a (markedMass ha hb x) 1) :=
    measurable_const.mul (measurable_const.div (marked_meas ha hb)).log
  exact (((measurable_localCode.comp measurable_harmonicDistribution).add
    (hs.smul measurable_const)).add measurable_const).prodMk
      (rim_meas.comp (sub_unit_meas ha hb))

def radialChart : ProbabilityMeasure Chart :=
  ⟨(sub_tilt ha hb).map (unitChart ha hb), by
    haveI := sub_tilt_probability ha hb
    exact Measure.isProbabilityMeasure_map (unitChart_meas ha hb).aemeasurable⟩

theorem chart_pair_field {L : ℝ} (hl : 0 < L) (x : Ω) (hm : markedMass ha hb x ≠ 0) :
    (putLength L (coefficients a L,unitChart ha hb x)).1 =
      (1 / boundaryCharge a) • insertion a x (shift a (markedMass ha hb x) L) := by
  have he : shift a (markedMass ha hb x) L =
      shift a (markedMass ha hb x) 1 + 2/a * Real.log L := by
    rw [shift,shift,Real.log_div hl.ne' hm,one_div,Real.log_inv]
    ring
  simp only [putLength,unitChart,coefficients,insertion,he,add_smul]
  rw [add_right_comm _ (a • _),← add_assoc]

theorem chart_pair_length (L : ℝ) (x : Ω) (g : Triple) :
    pack (placed ha hb g x L).2 =
      TripleAction.push target g (putLength L (coefficients a L,unitChart ha hb x)).2 := by
  haveI : IsFiniteMeasure (placed ha hb g x L).2 :=
    ⟨by rw [placed_mass]; exact ENNReal.ofReal_lt_top⟩
  apply length_injective
  rw [pack_length,push_length]
  change _ = (length (dilate L.toNNReal (asPerimeter (asRim (sub_unit ha hb x))))).map _
  rw [length_dilate,rim_length,Measure.map_smul]
  rfl

theorem local_placed {L : ℝ} (hl : 0 < L) (g : Triple) {x : Ω} (hx : regularSample x)
    (hm : markedMass ha hb x ≠ 0)
    (hv : recenter (placed ha hb g x L).1 ∈ field_support.choose) :
    (fromReadings (boundaryCharge a) (placed ha hb g x L),g) =
      chartRecord target a ((L,pre target target g),unitChart ha hb x) := by
  let u := putLength L (coefficients a L,unitChart ha hb x)
  change _ = (viewPair target (fieldView (weyl target)) u (pre target target g),
    pre target target (pre target target g))
  rw [← embed_pre target (pre target target g) u,pre_swap]
  refine Prod.ext ?_ rfl
  apply Prod.ext
  · change localCode ((1/boundaryCharge a) • toH
      (view a g (x,shift a (markedMass ha hb x) L))) = weyl target (u.1,pre target target g)
    rw [view_local ha g hx _ hv]
    unfold u
    rw [chart_pair_field ha hb hl x hm]
  · exact chart_pair_length ha hb L x g

theorem placed_chart_ae :
    ∀ᵐ L ∂lengthLaw a (radialConstant ha hb), ∀ᵐ g ∂imageHaar target, ∀ᵐ x ∂sub_tilt ha hb,
      (fromReadings (boundaryCharge a) (placed ha hb g x L),g) =
        chartRecord target a ((L,pre target target g),unitChart ha hb x) := by
  filter_upwards [placed_support ha hb field_support.choose_spec.1 field_support.choose_spec.2.1,
    positive_lengths _ _] with L hL hl
  filter_upwards [hL] with g hg
  rw [sub_tilt_equivalent ha hb] at hg ⊢
  filter_upwards [hg,regularSample_ae,sub_finite_positive ha hb] with x hv hx hp
  exact local_placed ha hb hl g hx (ENNReal.toReal_pos hp.1.ne' hp.2.1.ne).ne' hv

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmChartLaw -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmChartLaw : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmChartLaw : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmChartLaw : Nonempty B := ⟨unitMark⟩
local instance probPalmChartLaw : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

open NearCritical
/-! The harmonic identity on State with all three ordered marks retained. -/
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem chart_at_length (L : ℝ) {F : State → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ g, ∫⁻ v, F (chartRecord target a ((L,g),v)) ∂(radialChart ha hb).toMeasure
      ∂imageHaar target) =
    ∫⁻ g, ∫⁻ x, F (chartRecord target a ((L,pre target target g),unitChart ha hb x))
      ∂sub_tilt ha hb ∂imageHaar target := by
  let H := fun p : Triple × Chart => F (chartRecord target a ((L,p.1),p.2))
  have hh : Measurable H := hf.comp ((TripleAction.record_meas target a).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have hi := hh.lintegral_prod_right' (ν := (radialChart ha hb).toMeasure)
  have h := lintegral_map (μ := imageHaar target) hi (pre_cont target target).measurable
  rw [(pre_invariant target).map_eq] at h
  refine h.trans (lintegral_congr fun g => ?_)
  have hu : Measurable (fun u => H (pre target target g,u)) := hh.comp measurable_prodMk_left
  exact lintegral_map hu (unitChart_meas ha hb)

def power (a : ℝ) := 1 + 2 * boundaryCharge a / a

theorem local_chart_integral {F : State → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, F z ∂(records target (radialConstant ha hb) (power a) (radialChart ha hb)).map
      (chartRecord target a)) =
      ∫⁻ x, sampling a target (record ha hb x) (liftState (boundaryCharge a) F) ∂Pstd := by
  rw [lintegral_map hf (TripleAction.record_meas target a),chartRecord_integral target _ _ _ _ hf,
    (probability_radial ha hb target).choose_spec.2 _ (liftState_meas (boundaryCharge a) hf)]
  apply lintegral_congr_ae
  filter_upwards [placed_chart_ae ha hb] with L hL
  rw [chart_at_length ha hb L hf]
  apply lintegral_congr_ae
  filter_upwards [hL] with g hg
  apply lintegral_congr_ae
  filter_upwards [hg] with x hx
  exact congrArg F hx.symm

theorem chart_measure :
    (records target (radialConstant ha hb) (power a) (radialChart ha hb)).map
      (chartRecord target a) =
    ENNReal.ofReal (boundaryCharge a) •
      leftLaw target (boundaryCharge a) (radialJ_meas ha hb) := by
  apply Measure.ext_of_lintegral
  intro F hf
  rw [local_chart_integral ha hb hf,left_sampling ha hb target hf,lintegral_smul_measure,smul_eq_mul]

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFullLaw -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmFullLaw : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFullLaw : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFullLaw : Nonempty B := ⟨unitMark⟩
local instance probPalmFullLaw : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

open NearCritical
/-! Restore the independent Dirichlet GFF after the local harmonic identity.
The normalization is independent of the bulk charge. -/
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def diskConstant : ℝ := radialConstant ha hb / boundaryCharge a

theorem diskConstant_pos : 0 < diskConstant ha hb :=
  div_pos (radialConstant_pos ha hb) (charge_pos ha)

theorem chart_factor_scale :
    records target (diskConstant ha hb) (power a) (radialChart ha hb) =
      (ENNReal.ofReal (boundaryCharge a))⁻¹ •
        records target (radialConstant ha hb) (power a) (radialChart ha hb) := by
  rw [records,records,base_density _ (diskConstant_pos ha hb).le,
    base_density _ (radialConstant_pos ha hb).le,Measure.prod_smul_left,Measure.prod_smul_left,
    diskConstant,ENNReal.ofReal_div_of_pos (charge_pos ha),div_eq_mul_inv,mul_comm,smul_smul]

theorem radial_leftLaw :
    leftLaw target (boundaryCharge a) (radialJ_meas ha hb) =
      (records target (diskConstant ha hb) (power a) (radialChart ha hb)).map
        (chartRecord target a) := by
  rw [chart_factor_scale,Measure.map_smul,chart_measure,smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (charge_pos ha)).ne' ENNReal.ofReal_ne_top,
    one_smul]

theorem radial_marked :
    MarkedFormula target a (diskConstant ha hb) (radialChart ha hb) (radialJ ha hb) := by
  intro A A' p hp F hf
  exact full_product target A A' a (diskConstant ha hb) (power a) (radialChart ha hb)
    hp (charge_pos ha) (radialJ_meas ha hb) (radial_leftLaw ha hb) hf

theorem radial_joint_full :
    JointFormula target a (diskConstant ha hb) (radialChart ha hb) (radialJ ha hb) :=
  forget_marks (radial_marked ha hb)

end DiskDet.TripleAction.Palm

end
end

/-! ## RadialRestriction -/
section
/-! # Recover the normalized restriction to positive additive constant

The harmonic readout is equivariant almost everywhere for each fixed
automorphism. Under the normalized restriction it yields standard
Gaussian coordinates with no bias in their law.
-/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization Sobolev HarmonicMass HarmonicKernel TwoCharge
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
open PerimeterDraw SequenceLaw
local instance prob_seq : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance const_sigma (b : ℝ) : SigmaFinite (constantLaw b) := by
  unfold constantLaw
  infer_instance

def extract (B : SmoothBasis) (p : ℝ) (w : LocalDual) :=
  w - (1/p) • localCode (Readout.field id (bulk B.e) (bulkCode B p w))

theorem extract_meas (B : SmoothBasis) (p : ℝ) : Measurable (extract B p) :=
  measurable_id'.sub (measurable_const.smul (measurable_localCode.comp
    ((Readout.measurable_field id (bulk B.e)).comp (code_meas B p))))

theorem extract_restore (B : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    ∀ᵐ z ∂(harmonicLaw b).prod (gaussianLaw B.e).toMeasure,
      extract B p (restoreH p z) = z.1 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    ((extract_meas B p).comp (restoreH_meas p)) measurable_fst)).mpr
  filter_upwards [localH_harmonic hb] with w hw
  exact (remove_bulk B hp (x := (w,(0 : FiniteMeasure BoundaryPoint))) hw).mono fun y hy => congrArg Prod.fst hy

theorem extract_law_local (B : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    MeasurePreserving (extract B p) (localLaw B p b) (harmonicLaw b) := by
  refine ⟨extract_meas B p,?_⟩
  rw [split_local B hp hb,Measure.map_map (extract_meas B p) (restoreH_meas p),
    Measure.map_congr (show (extract B p ∘ restoreH p) =ᵐ[(harmonicLaw b).prod
      (gaussianLaw B.e).toMeasure] Prod.fst from extract_restore B hp hb),
    Measure.map_fst_prod,measure_univ,one_smul]

theorem extract_change (t g : Triple) (B : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    ∀ᵐ w ∂localLaw B p b, extract B p (change t w g) = change t (extract B p w) g := by
  have hh := harmonic_invariant t g hb
  have hg := gff_preserving g t B B
  have h : MeasurePreserving (Prod.map (fun w => change t w g) (onDensity g t).adjoint)
      ((harmonicLaw b).prod (gaussianLaw B.e).toMeasure)
      ((harmonicLaw b).prod (gaussianLaw B.e).toMeasure) := by
    refine ⟨hh.measurable.prodMap hg.measurable,?_⟩
    rw [← Measure.map_prod_map _ _ hh.measurable hg.measurable,hh.map_eq,hg.map_eq]
  rw [split_local B hp hb]
  apply (ae_map_iff (restoreH_meas p).aemeasurable (measurableSet_eq_fun
    ((extract_meas B p).comp hh.measurable) (hh.measurable.comp (extract_meas B p)))).mpr
  filter_upwards [extract_restore B hp hb,
    h.quasiMeasurePreserving.ae (extract_restore B hp hb)] with z hz hy
  have e : change t (restoreH p z) g =
      restoreH p (change t z.1 g,(onDensity g t).adjoint z.2) := by
    simp only [restoreH,change,weyl,map_add,map_smul,pull_code]
    rw [add_right_comm]
  simp only [Function.comp_apply]
  rw [e,hz]
  exact hy

def readH (B : SmoothBasis) (p b : ℝ) := FourierRead b ∘ extract B p
theorem readH_meas (B : SmoothBasis) (p b : ℝ) : Measurable (readH B p b) :=
  (fourier_meas b).comp (extract_meas B p)

theorem readH_law (B : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    MeasurePreserving (readH B p b) (localLaw B p b) (harmonicSource b) := by
  refine MeasurePreserving.comp (f := extract B p) ⟨fourier_meas b,?_⟩ (extract_law_local B hp hb)
  rw [harmonicLaw,Measure.map_map (fourier_meas b) (localH_meas b)]
  exact (Measure.map_congr (show FourierRead b ∘ localH b =ᵐ[harmonicSource b] id from
    fourier_ae B hb)).trans Measure.map_id

def chargeMass (b : ℝ) := constantLaw b (Ioi 0)
theorem charge_mass {b : ℝ} (hb : 0 < b) : 0 < chargeMass b ∧ chargeMass b < ∞ := by
  have ha : (volume : Measure ℝ) ≪ constantLaw b :=
    withDensity_absolutelyContinuous' (by fun_prop)
      (ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  have hh : IsFiniteMeasure ((constantLaw b).restrict (Ioi 0)) :=
    FullField.finite_constant_restrict (sq_pos_of_pos hb) bddBelow_Ioi
  constructor
  · exact pos_iff_ne_zero.mpr fun h => ENNReal.top_ne_zero ((ha h |>.symm.trans Real.volume_Ioi).symm)
  · rw [chargeMass,← Measure.restrict_apply_univ]
    exact measure_lt_top _ _

def positiveLaw (B : SmoothBasis) (p b : ℝ) :=
  (chargeMass b)⁻¹ • (localLaw B p b).restrict {w | 0 < (readH B p b w).2}

theorem positive_source (B : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    MeasurePreserving (fun w => (readH B p b w).1) (positiveLaw B p b) Pstd := by
  have h := ((readH_law B hp hb).restrict_preimage (s := {x : HarmonicSample | 0 < x.2})
    (measurableSet_lt measurable_const measurable_snd)).smul_measure ((chargeMass b)⁻¹)
  refine MeasurePreserving.comp (f := readH B p b) ⟨measurable_fst,?_⟩ h
  have e : {x : HarmonicSample | 0 < x.2} = univ ×ˢ Ioi (0:ℝ) := by ext; simp
  rw [e,harmonicSource,← Measure.prod_restrict,Measure.restrict_univ,Measure.map_smul,
    Measure.map_fst_prod,Measure.restrict_apply_univ,smul_smul,
    show constantLaw b (Ioi 0) = chargeMass b from rfl,
    ENNReal.inv_mul_cancel (charge_mass hb).1.ne' (charge_mass hb).2.ne,one_smul]

theorem positive_prob (B : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    IsProbabilityMeasure (positiveLaw B p b) := by
  constructor
  have h := (positive_source B hp hb).map_eq
  have he := congrArg (fun μ => μ univ) h
  dsimp only at he
  rwa [Measure.map_apply (positive_source B hp hb).measurable MeasurableSet.univ,
    preimage_univ,measure_univ (μ := Pstd)] at he
end DiskDet.TripleAction

end
end

/-! ## MarkedDiskLift -/
section
/-! # Invariant boundary marks for a uniform law of disks

Right invariance of the disk group supplies field invariance directly
from uniform embedding. This step does not use a chaos readout.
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

theorem uniform_right {W G X : Type*} [MeasurableSpace W] [MeasurableSpace G]
    [MeasurableSpace X] {L : Measure W} {M : Measure G} {δ : Measure X}
    {φ : W → G → W} {repr : X → W} (hu : Uniform L M φ δ repr)
    (hm : Measurable (Function.uncurry φ)) (a : G) (R : G → G)
    (hr : MeasurePreserving R M M) (hc : ∀ w g, φ (φ w g) a = φ w (R g)) :
    MeasurePreserving (fun w => φ w a) L L := by
  have ha : Measurable (fun w => φ w a) := hm.comp measurable_prodMk_right
  refine ⟨ha,?_⟩
  apply Measure.ext_of_lintegral
  intro F hf
  have h : Measurable (fun w => F (φ w a)) := hf.comp ha
  rw [lintegral_map hf ha,(hu _ h).2,(hu _ hf).2]
  apply lintegral_congr
  intro d
  have hg : Measurable (fun g => F (φ (repr d) g)) :=
    hf.comp (hm.comp measurable_prodMk_left)
  unfold orbit
  simp only [hc]
  exact hr.lintegral_comp hg

theorem uniform_invariant (t : Triple) {L : Measure LocalDual} {δ : Measure (Surface t)}
    (hu : uniformDisk t L δ) (a : Triple) :
    MeasurePreserving (fun w => change t w a) L L :=
  uniform_right hu (change_meas t) a (fun g => act t g a) (right_preserving t a)
    (fun w g => change_comp t w g a)

def firstMark (g : Triple) : Boundary := ⟨pole g,g.property.1⟩

theorem firstMark_meas : Measurable firstMark :=
  (show Continuous firstMark from
    (continuous_fst.comp continuous_subtype_val).subtype_mk _).measurable

def inverseEdge (t a : Triple) := edge a t

theorem firstMark_move (t a g : Triple) :
    inverseEdge t a (firstMark g) = firstMark (act t (pre t t a) g) := by
  apply Subtype.ext
  exact move_chart a t t g.property.1.le

/-- The direction (ii) → (iii) on the quotient of the local Weyl fields. -/
theorem mark_disk (t : Triple) {L : Measure LocalDual} [SigmaFinite L]
    {δ : Measure (Surface t)} (hu : uniformDisk t L δ) :
    Marked L (change t) (inverseEdge t) := by
  letI := groupAt t
  exact uniform_to_one_mark (left_preserving t t) (change_meas t) (change_comp t)
    (uniform_invariant t hu) hu firstMark firstMark_meas (inverseEdge t)
    (fun a => edge_meas a t) (firstMark_move t)

theorem marked_local (t : Triple) (B A : SmoothBasis) {p β C : ℝ}
    (hp : 0 < p) (hb : 0 < β)
    {ν : ProbabilityMeasure Chart} {J : H0 → Perimeter} (h : JointFormula t β C ν J) :
    Marked (localLaw B p (boundaryCharge β)) (change t) (inverseEdge t) := by
  letI := local_sigma B hp (charge_positive hb)
  exact mark_disk t (perimeter_mixture t B A hp hb h)

end DiskDet.TripleAction

end
end

/-! ## RadialMarkLaw -/
section
/-! # Rotations, disk translations and the radial observation of a marked field -/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization Sobolev HarmonicMass HarmonicKernel TwoCharge
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
open UniformEmbedding RadialMeasure RadialPairMoment
local instance const_sigma_r (b : ℝ) : SigmaFinite (constantLaw b) := by
  unfold constantLaw
  infer_instance

def offset (B : SmoothBasis) (p b : ℝ) (w : LocalDual) := (readH B p b w).2

theorem offset_meas (B : SmoothBasis) (p b : ℝ) : Measurable (offset B p b) :=
  (readH_meas B p b).snd

theorem log_at_zero (t g : Triple) :
    logTerm t g 0 = Real.log (1 - ‖normalize t g 0‖ ^ 2) := by
  obtain ⟨u,a,hu,ha,h⟩ := normal_form t g
  have hz : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hn : ‖automorphism u a 0‖ = ‖a‖ := by simp [automorphism,hu]
  rw [logTerm,(h.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq,
    log_derivative_automorphism hu ha (by simp),h hz,hn,HarmonicKernel.diagonal ha,
    show K 0 a = 0 by simp [K]]
  ring

theorem offset_change (t g : Triple) (B : SmoothBasis) {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b) {F : (ℕ → ℝ) → ℝ} (hf : Measurable F)
    (he : ∀ᵐ x ∂Pstd, F x = field x (normalize t g 0)) :
    ∀ᵐ w ∂localLaw B p b, offset B p b (change t w g) =
      offset B p b w + F (readH B p b w).1 / b + Real.log (1 - ‖normalize t g 0‖ ^ 2) := by
  let R := fun v => localRead average v + F (FourierRead b v).1 / b + logTerm t g 0
  have hr : Measurable R := ((localRead average).continuous.measurable.add
    ((hf.comp (fourier_meas b).fst).div_const b)).add_const _
  have h : ∀ᵐ v ∂harmonicLaw b, localRead average (change t v g) = R v := by
    apply (ae_map_iff (localH_meas b).aemeasurable (measurableSet_eq_fun
      ((localRead average).continuous.measurable.comp (weyl_cont t g).measurable) hr)).mpr
    have hu : ∀ᵐ x ∂harmonicSource b, F x.1 = field x.1 (normalize t g 0) :=
      Measure.quasiMeasurePreserving_fst.ae he
    filter_upwards [moved_zero t g B hb,fourier_ae B hb,hu] with x hx hk hy
    change localRead average (change t (localH b x) g) = R (localH b x)
    dsimp only [R]
    rw [hx,hk,hy,show localRead average (localH b x) = x.2 from congrArg Prod.snd hk,
      movedH,plainH,add_comm _ x.2]
  filter_upwards [extract_change t g B hp hb,(extract_law_local B hp hb).quasiMeasurePreserving.ae h]
    with w hw hh
  change localRead average (extract B p (change t w g)) = _
  rw [hw,← log_at_zero t g]
  exact hh

theorem offset_rotation (t : Triple) (B : SmoothBasis) {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b) (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ g, (∀ᵐ w ∂localLaw B p b, offset B p b (change t w g) = offset B p b w) ∧
      ∀ x : Boundary, (inverseEdge t g x).val = u * x.val := by
  obtain ⟨a,ha⟩ := rotation t hu
  let g := pre t t a
  have he (z : ℂ) (hz : Inside z) : normalize g t z = u * z := by
    rw [show g = pre t t a from rfl,pre_normalize t t a hz,← ha z hz,mul_comm]
  have hz : normalize t g 0 = 0 := by
    have h := he 0 (by simp [Inside])
    rw [mul_zero] at h
    exact (congrArg (normalize t g) h).symm.trans (normalize_inverse g t (by simp))
  refine ⟨g,?_,fun x => he x.val x.property.le⟩
  have h := offset_change t g B hp hb (F := fun _ => 0) measurable_const
    (ae_of_all _ fun x => by rw [hz,field_zero])
  simpa [hz] using h

def radialRead (B : SmoothBasis) (p b r : ℝ) (w : LocalDual) :=
  radial r (readH B p b w).1

theorem radialRead_meas (B : SmoothBasis) (p b r : ℝ) :
    Measurable (Function.uncurry (radialRead B p b r)) :=
  (radial_measurable r).comp ((readH_meas B p b).fst.prodMap measurable_id)

theorem offset_translation (t : Triple) (B : SmoothBasis) {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b) (r s : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hs : 1-r^2 = Real.exp (-s)) (z : Boundary) :
    ∃ g, (∀ᵐ w ∂localLaw B p b, offset B p b (change t w g) =
      offset B p b w + radialRead B p b r w z / b - s) ∧
      ∀ x : Boundary, UniformEmbedding.diskMap (↑r * z.val) (inverseEdge t g x).val = x.val := by
  obtain ⟨g,hg⟩ := translation t ((radial_norm hr.le z).trans_lt hr')
  have he : normalize t g 0 = ↑r * z.val := by
    rw [← hg 0 (by simp [Inside])]
    simp [UniformEmbedding.diskMap]
  refine ⟨g,?_,?_⟩
  · have hh := offset_change t g B hp hb (F := fun x => radial r x z)
      ((radial_measurable r).comp measurable_prodMk_right)
      (regular_ae.mono fun x h => by rw [he]; exact radial_eq h ⟨hr.le,hr'⟩ z)
    rw [he,radial_norm hr.le z,hs,Real.log_exp] at hh
    exact hh
  · intro x
    rw [hg _ (inverseEdge t g x).property.le]
    exact normalize_inverse g t x.property.le

theorem radialRead_gaussian (B : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    (r s : ℝ) (hr : 0 < r) (hr' : r < 1) (hs : 1-r^2 = Real.exp (-s)) (z : Boundary) :
    (positiveLaw B p b).map (fun w => radialRead B p b r w z) =
      gaussianReal 0 (2*s).toNNReal := by
  have h := positive_source B hp hb
  have hm : Measurable (fun x => radial r x z) :=
    (radial_measurable r).comp measurable_prodMk_right
  have he : (Pstd).map (fun x => radial r x z) =
      (Pstd).map (fun x => field x (↑r * z.val)) :=
    Measure.map_congr (regular_ae.mono fun _ h => radial_eq h ⟨hr.le,hr'⟩ z)
  have hz := (radial_norm hr.le z).trans_lt hr'
  refine Eq.trans ?_ (he.trans ?_)
  · rw [← h.map_eq,Measure.map_map hm h.measurable]
    rfl
  rw [field_gaussian hz,HarmonicKernel.diagonal hz,radial_norm hr.le z,hs,Real.log_exp,
      show -2 * -s = 2*s by ring]
end DiskDet.TripleAction

end
end

/-! ## MarkObstruction -/
section
/-! # The single-mark obstruction on the actual disk measure

A single full-support chaos exponent above the boundary charge suffices.
The second moment construction supplies every exponent with a² < 2.
No claim about the missing exponents is used for that corollary.
-/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization Sobolev HarmonicMass HarmonicKernel TwoCharge
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
open UniformEmbedding RadialMeasure RadialPairMoment

theorem marked_dominates (t : Triple) (B : SmoothBasis) {p b a : ℝ}
    (hp : 0 < p) (hb : 0 < b) (ha : a < 2)
    (h : Marked (localLaw B p b) (change t) (inverseEdge t))
    (hchaos : FullSupportChaos Pstd mCircle radial a) : a ≤ b := by
  by_contra! hba
  obtain ⟨J,hJ,hinv⟩ := h
  have hf : MeasurePreserving Prod.fst J (localLaw B p b) := ⟨measurable_fst,hJ⟩
  let k := (chargeMass b)⁻¹
  let c := fun x : LocalDual × Boundary => offset B p b x.1
  let P := k • J.restrict {x | 0 < c x}
  have hc : Measurable c := (offset_meas B p b).comp measurable_fst
  have hr : MeasurePreserving Prod.fst P (positiveLaw B p b) :=
    (hf.restrict_preimage (measurableSet_lt measurable_const (offset_meas B p b))).smul_measure k
  haveI : IsProbabilityMeasure P := by
    constructor
    have h1 := (positive_prob B hp hb).measure_univ
    rw [← hr.map_eq,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at h1
    exact h1
  have hrot : RotationInvariant P Prod.snd := by
    apply rotation_restrict measurable_snd J k c hc rfl
    intro u hu
    obtain ⟨g,hg,hx⟩ := offset_rotation t B hp hb u hu
    exact ⟨_,hinv g,hf.quasiMeasurePreserving.ae hg,ae_of_all _ fun x => hx x.2⟩
  let H := fun r (x : LocalDual × Boundary) => radialRead B p b r x.1
  have hm (r) : Measurable (Function.uncurry (H r)) :=
    (radialRead_meas B p b r).comp (show Measurable (fun x : (LocalDual × Boundary) × Boundary =>
      (x.1.1,x.2)) from measurable_fst.fst.prodMk measurable_snd)
  have hd : FullSupportChaos P mCircle H a :=
    hchaos.pullback ((positive_source B hp hb).comp hr)
  obtain ⟨s,r,ν,μ,ht,hs,hν,hl,hμ⟩ := hd
  refine marked_obstruction (P := P) mCircle hba ha (hb.trans hba).le s r (fun n => (hs n).1)
    (fun n => (hs n).2.1.le) ht (fun n => H (r n)) (fun n => hm _) ?_
    ν hν μ hl hμ Prod.snd measurable_snd ?_
  · intro n z
    obtain ⟨_,h₁,h₂,h₃⟩ := hs n
    have hm' : Measurable (fun w => radialRead B p b (r n) w z) :=
      ((show Measurable (fun x => radial (r n) x z) from
        (radial_measurable _).comp measurable_prodMk_right).comp (readH_meas B p b).fst)
    rw [← radialRead_gaussian B hp hb _ _ h₁ h₂ h₃ z,← hr.map_eq,Measure.map_map hm' measurable_fst]
    rfl
  · intro n z
    obtain ⟨_,h₁,h₂,h₃⟩ := hs n
    obtain ⟨g,hg,hx⟩ := offset_translation t B hp hb _ _ h₁ h₂ h₃ z
    exact mark_bound measurable_snd hrot J k c hc rfl hb h₁.le h₂ h₃ (fun x => H (r n) x z)
      z _ (hinv g) (hf.quasiMeasurePreserving.ae hg) (ae_of_all _ fun x => hx x.2)

theorem mark_second_moment (t : Triple) (B : SmoothBasis) {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b)
    (h : Marked (localLaw B p b) (change t) (inverseEdge t)) : Real.sqrt 2 ≤ b := by
  by_contra! hx
  obtain ⟨a,hba,ha⟩ := exists_between hx
  have hi := hb.trans hba
  have he : a^2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact hba.not_ge (marked_dominates t B hp hb (by nlinarith : a < 2) h (support_chaos he))

theorem no_uniform_low (t : Triple) (B : SmoothBasis) {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b) (hsmall : b < Real.sqrt 2) (δ : Measure (Surface t)) :
    ¬ uniformDisk t (localLaw B p b) δ := by
  letI := local_sigma B hp hb
  intro h
  exact hsmall.not_ge (mark_second_moment t B hp hb (mark_disk t h))

/-- The remaining gap in this direction can be addressed by any cofinal
sequence of full-support exponents, with no common convergence event needed. -/
theorem mark_necessity (t : Triple) (B : SmoothBasis) {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b)
    (h : Marked (localLaw B p b) (change t) (inverseEdge t))
    (hchaos : ∀ q : ℝ, Real.sqrt 2 ≤ q → q < 2 →
      ∃ a : ℝ, q < a ∧ a < 2 ∧ FullSupportChaos Pstd mCircle radial a) : 2 ≤ b := by
  by_contra! hx
  obtain ⟨a,hba,ha,he⟩ := hchaos b (mark_second_moment t B hp hb h) hx
  exact hba.not_ge (marked_dominates t B hp hb ha h he)
end DiskDet.TripleAction

end
end
