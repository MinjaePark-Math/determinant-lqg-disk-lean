import DiskDet.RadialInsertionBound
import DiskDet.RecoverySubcriticalCircle
import DiskDet.RadialCircleChaos
import Mathlib.MeasureTheory.Integral.Pi

/-! ## RadialSampleEnergy -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdRadialInsertionBound : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountRadialInsertionBound : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! Almost sure integrability of the singular power at a deterministic
boundary mark, with respect to the same radial random measure. -/
open Real
def ballSeries (a : ℝ) (w : B) (μ : Measure B) :=
  ∑' j : ℕ, ENNReal.ofReal (exp (a^2/2*j)) * μ (cap j w)

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem series_finite (w : B) :
    ∀ᵐ x ∂Pstd, ballSeries a w (sub_limit ha hb x : Measure B) ≠ ∞ := by
  filter_upwards [budget_finite ha hb w, path_small w
    (div_pos (slack_pos ha hb) ha) 0] with x hx he
  obtain ⟨k,hk⟩ := eventually_atTop.1 he
  let f := fun j : ℕ => a/2*obs (pt j w) x - slack a*j
  let C := ∑ j ∈ Finset.range k, |f j|
  have hC (j : ℕ) : f j ≤ C := by
    by_cases h : j < k
    · exact (le_abs_self _).trans (Finset.single_le_sum
        (f := fun i => |f i|) (fun i _ => abs_nonneg _) (Finset.mem_range.mpr h))
    have he' := mul_le_mul_of_nonneg_left (hk j (le_of_not_gt h)) ha.le
    unfold pathAt at he'
    have hh : a * (slack a/a) = slack a := by field_simp
    have hf : f j ≤ 0 := by
      unfold f
      linarith [congrArg (fun y : ℝ => y*j) hh]
    exact hf.trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := exp C)) hx) ?_
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  unfold budgetTerm compensate
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (mul_nonneg (exp_pos _).le (exp_pos _).le),← exp_add,← exp_add]
  apply mul_le_mul_right'
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have h := hC j
  unfold f at h
  linarith

def spike (a : ℝ) (w : B) (j : ℕ) (z : B) :=
  (cap j w).indicator (fun _ => ENNReal.ofReal (exp (a^2/2*j))) z

theorem spike_bound (a : ℝ) (w z : B) :
    ENNReal.ofReal (kernel a 1 (w,z)) ≤
      1 + ENNReal.ofReal (exp (a^2/2)) * ∑' j, spike a w j z := by
  by_cases h : 0 < ‖z.val-w.val‖ ∧ ‖z.val-w.val‖ ≤ 1
  · let s := -Real.log ‖z.val-w.val‖
    let j := ⌊s⌋₊
    have hl : (j:ℝ) ≤ s := Nat.floor_le (neg_nonneg.mpr (Real.log_nonpos h.1.le h.2))
    have hu : s < (j:ℝ)+1 := Nat.lt_floor_add_one _
    have hcap : z ∈ cap j w := (Real.log_le_iff_le_exp h.1).mp (by unfold s at hl;linarith)
    refine le_trans ?_ (le_add_left (mul_le_mul_left'
      (ENNReal.le_tsum (f := fun i => spike a w i z) j) _))
    rw [spike,indicator_of_mem hcap,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    simp only [kernel,Complex.ofReal_one,one_mul]
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    unfold s at hu
    linarith [mul_le_mul_of_nonneg_left hu.le (sq_nonneg a)]
  · have hs : 0 ≤ Real.log ‖z.val-w.val‖ := by
      by_cases he : ‖z.val-w.val‖ = 0
      · simp [he]
      exact Real.log_nonneg (le_of_not_ge fun hd => h ⟨lt_of_le_of_ne (norm_nonneg _) (Ne.symm he),hd⟩)
    refine le_trans ?_ le_self_add
    simp only [kernel,Complex.ofReal_one,one_mul]
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hs))

theorem single_mark_finite (w : B) :
    ∀ᵐ x ∂Pstd, Integrable (fun z => kernel a 1 (w,z)) (sub_limit ha hb x : Measure B) := by
  filter_upwards [series_finite ha hb w] with x hx
  let μ : Measure B := sub_limit ha hb x
  have hm : Measurable (fun z => kernel a 1 (w,z)) :=
    (measurable_kernel a 1).comp (measurable_const.prodMk measurable_id)
  refine ⟨hm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have h (z : B) : ‖kernel a 1 (w,z)‖ₑ = ENNReal.ofReal (kernel a 1 (w,z)) :=
    Real.enorm_of_nonneg (exp_pos _).le
  simp_rw [h]
  refine lt_of_le_of_lt (lintegral_mono (spike_bound a w)) ?_
  have hf (j : ℕ) : Measurable (spike a w j) :=
    measurable_const.indicator (cap_meas j w)
  rw [lintegral_add_left measurable_const,lintegral_const,one_mul,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_tsum (fun j => (hf j).aemeasurable)]
  have he (j : ℕ) : (∫⁻ z, spike a w j z ∂μ) =
      ENNReal.ofReal (exp (a^2/2*j)) * μ (cap j w) := by
    unfold spike
    rw [lintegral_indicator (cap_meas j w),setLIntegral_const]
  change μ univ + _ * (∑' j, ∫⁻ z, spike a w j z ∂μ) < ∞
  simp_rw [he]
  exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,(ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx).lt_top⟩

end DiskDet.TripleAction

end
end

/-! ## SubcriticalInsertions -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 230000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdRadialSampleEnergy : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountRadialSampleEnergy : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! The three singular weights of the marked disk, applied to the
actual subcritical circle chaos. Finiteness is an almost sure statement. -/
open Real
local instance insCompact : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

theorem marks_finite : Set.Finite {w : B | w.val^3 = 1} := by
  classical
  let T := (Polynomial.nthRootsFinset 3 (1:ℂ)).preimage (fun z : B => z.val)
    Subtype.val_injective.injOn
  apply T.finite_toSet.subset
  intro w hw
  exact Finset.mem_preimage.mpr ((Polynomial.mem_nthRootsFinset
    (show 0 < 3 by decide) (1:ℂ)).mpr hw)

theorem insert_local (a : ℝ) (w : B) (hw : w.val^3 = 1) :
    ∀ᶠ z : B in 𝓝 w, insertion a z ≤ kernel a 1 (w,z) := by
  let P := fun z : B => z.val^2 + z.val*w.val + w.val^2
  have hp : 1 < ‖P w‖ := by
    rw [show P w = (3 : ℂ)*w.val^2 by unfold P;ring,norm_mul,norm_pow,w.property]
    norm_num
  have hc : Continuous (fun z => ‖P z‖) := by unfold P;fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with z hz
  simp only [insertion,kernel,Complex.ofReal_one,one_mul]
  by_cases h : z = w
  · simp [h,hw]
  have hpos := norm_sub_pos_iff.mpr (mt Subtype.ext h)
  have he : ‖z.val-w.val‖ ≤ ‖1-z.val^3‖ := by
    rw [norm_sub_rev (1:ℂ),show z.val^3 - 1 = (z.val-w.val)*P z by
      unfold P;linear_combination hw,norm_mul]
    exact le_mul_of_one_le_right hpos.le hz.le
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.log_le_log hpos he)
    (neg_nonpos.mpr (by positivity)))

theorem integrable_three (a : ℝ) (μ : Measure B) [IsFiniteMeasure μ]
    (h : ∀ w : B, w.val^3 = 1 → Integrable (fun z => kernel a 1 (w,z)) μ) :
    Integrable (insertion a) μ := by
  have hl : LocallyIntegrable (insertion a) μ := by
    intro w
    by_cases hw : w.val^3 = 1
    · let A := {z : B | insertion a z ≤ kernel a 1 (w,z)}
      have hm : MeasurableSet A := measurableSet_le (measurable_insertion a)
        ((measurable_kernel a 1).comp (measurable_const.prodMk measurable_id))
      refine ⟨A,insert_local a w hw,?_⟩
      apply (h w hw).restrict.mono' (measurable_insertion a).aestronglyMeasurable
      filter_upwards [ae_restrict_mem hm] with z hz
      rw [Real.norm_of_nonneg (show 0 ≤ insertion a z from (exp_pos _).le)]
      exact hz
    · have hc : ContinuousAt (insertion a) w := by
        have hn : ‖1 - w.val^3‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hw))
        unfold insertion
        fun_prop (disch := exact hn)
      let A := {z : B | insertion a z < insertion a w + 1}
      have hm : MeasurableSet A := measurableSet_lt (measurable_insertion a) measurable_const
      refine ⟨A,hc.eventually (gt_mem_nhds (lt_add_one _)),?_⟩
      apply (integrable_const (insertion a w + 1)).mono' (measurable_insertion a).aestronglyMeasurable
      filter_upwards [ae_restrict_mem hm] with z hz
      rw [Real.norm_of_nonneg (show 0 ≤ insertion a z from (exp_pos _).le)]
      exact le_of_lt hz
  simpa using hl.integrableOn_isCompact isCompact_univ

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem sub_integrable_insertion :
    ∀ᵐ x ∂Pstd, Integrable (insertion a) (sub_limit ha hb x : Measure B) := by
  have h : ∀ᵐ x ∂Pstd, ∀ w ∈ {w : B | w.val^3 = 1},
      Integrable (fun z => kernel a 1 (w,z)) (sub_limit ha hb x : Measure B) :=
    (ae_ball_iff marks_finite.countable).mpr fun w _ => single_mark_finite ha hb w
  exact h.mono fun _ hx => integrable_three _ _ hx

def sub_inserted (x : Ω) :=
  (sub_limit ha hb x : Measure B).withDensity fun z => ENNReal.ofReal (insertion a z)

theorem sub_inserted_measurable : Measurable (sub_inserted ha hb) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [sub_inserted, withDensity_apply _ hs, ← lintegral_indicator hs]
  exact (Measure.measurable_lintegral ((measurable_insertion a).ennreal_ofReal.indicator hs)).comp
    (sub_limit_meas ha hb)


theorem sub_finite_positive :
    ∀ᵐ x ∂Pstd, 0 < sub_inserted ha hb x univ ∧ sub_inserted ha hb x univ < ⊤ ∧
      NoAtoms (sub_inserted ha hb x) ∧ (sub_inserted ha hb x).IsOpenPosMeasure := by
  filter_upwards [sub_integrable_insertion ha hb, sub_atomless ha hb,
    sub_full_support ha hb] with x hi hn ho
  have hab : (sub_limit ha hb x : Measure B) ≪ sub_inserted ha hb x :=
    withDensity_absolutelyContinuous' (measurable_insertion a).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  have hp : (sub_inserted ha hb x).IsOpenPosMeasure :=
    ⟨fun s hs hne h => ho.open_pos s hs hne (hab h)⟩
  have hf : sub_inserted ha hb x univ < ⊤ := by
    rw [sub_inserted,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hi.lintegral_lt_top
  exact ⟨pos_iff_ne_zero.mpr (hp.open_pos _ isOpen_univ ⟨point 0,trivial⟩),hf,
    ⟨fun z => withDensity_absolutelyContinuous _ _ (measure_singleton z)⟩,hp⟩

theorem sub_inserted_version :
    ∀ᵐ x ∂Pstd, (RadialMeasure.weighted (insertion a) (sub_limit ha hb x) : Measure B) = sub_inserted ha hb x :=
  (sub_integrable_insertion ha hb).mono fun _ hx => weight_eq hx

theorem sub_inserted_nonzero :
    ∀ᵐ x ∂Pstd, RadialMeasure.weighted (insertion a) (sub_limit ha hb x) ≠ 0 := by
  filter_upwards [sub_inserted_version ha hb,sub_finite_positive ha hb] with x hx hp
  intro h
  rw [h] at hx
  exact hp.1.ne' (by rw [← hx]; rfl)

end DiskDet.TripleAction

end
end

/-! ## InsertionComparison -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 265000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdRadialPalmLaw : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountRadialPalmLaw : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! Comparisons for the one-point Palm transform at scale r, both
before removal of the field cutoff and on the limiting circle measure. -/
open Real RadialWeak
local instance cmpCompact : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

def unitMark : B := ⟨1,norm_one⟩
def expense (a d : ℝ) := exp (a^2/2 * Real.log d)
theorem expense_pos (a d : ℝ) : 0 < expense a d := exp_pos _

theorem power_chord (a : ℝ) {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (h : x ≤ c*y) :
    exp (-(a^2/2)*Real.log y) ≤ expense a c * exp (-(a^2/2)*Real.log x) := by
  have hl := Real.log_le_log hx h
  rw [Real.log_mul hc.ne' hy.ne'] at hl
  rw [expense,← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg a)]

theorem radial_gap_pos {r : ℝ} (hr : r ∈ Irad) (z : B) :
    0 < ‖z.val - (r:ℂ)*unitMark.val‖ := by
  have h := norm_sub_norm_le z.val ((r:ℂ)*unitMark.val)
  rw [z.property,radial_norm hr.1] at h
  exact (sub_pos.mpr hr.2).trans_le h

theorem compare_reg {r t : ℝ} (hr : r ∈ Irad) (ht : t ∈ Irad) (a : ℝ) (z : B) :
    kernel a (r*t) (unitMark,z) ≤ expense a 2 * kernel a r (unitMark,z) := by
  apply power_chord a (radial_gap_pos hr z) (radial_gap_pos (prod_rad hr ht) z) (by norm_num)
  have h := norm_sub_norm_le z.val (((r*t : ℝ) : ℂ)*unitMark.val)
  rw [z.property,radial_norm (prod_rad hr ht).1] at h
  have hd := norm_sub_le_norm_sub_add_norm_sub z.val (((r*t : ℝ) : ℂ)*unitMark.val)
    ((r:ℂ)*unitMark.val)
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,unitMark.property,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_right hr.1 ht.2.le))] at hd
  linarith [hr.2]

theorem compare_ins {r : ℝ} (hr : r ∈ Irad) (a : ℝ) (z : B) (hz : z.val^3 ≠ 1) :
    kernel a r (unitMark,z) ≤ expense a 6 * insertion a z := by
  apply power_chord a (norm_sub_pos_iff.mpr (Ne.symm hz)) (radial_gap_pos hr z) (by norm_num)
  have h := chord_bound hr.1 unitMark z
  have hs : ‖z.val^2 + z.val + 1‖ ≤ 3 := by
    refine (norm_add_le _ _).trans ?_
    have hl := norm_add_le (z.val^2) z.val
    rw [norm_pow,z.property] at hl
    rw [norm_one]
    linarith
  rw [norm_sub_rev (1:ℂ),show z.val^3 - 1 = (z.val - 1)*(z.val^2+z.val+1) by ring,norm_mul]
  change ‖z.val - 1‖ / 2 ≤ _ at h
  linarith [mul_le_mul_of_nonneg_left hs (norm_nonneg (z.val-1))]

def fixedTest (a r : ℝ) (hr : r ∈ Irad) : C(B,ℝ) :=
  ⟨fun z => kernel a r (unitMark,z),kernel_cont hr a unitMark⟩

theorem palm_cutoff_le {r t : ℝ} (hr : r ∈ Irad) (ht : t ∈ Irad) (a : ℝ)
    {x : Ω} (hx : x ∉ exceptional) :
    palmMass a r t unitMark x ≤
      expense a 2 * value (cutoff a t ht x) (fixedTest a r hr) := by
  unfold value cutoff palmMass
  change _ ≤ expense a 2 * ∫ z, kernel a r (unitMark,z)
    ∂mCircle.withDensity (fun z => ENNReal.ofReal (W a t x z))
  rw [integral_withDensity_eq_integral_toReal_smul (W_continuous a ht x).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← integral_const_mul]
  simp only [ENNReal.toReal_ofReal (W_pos _ _ _ _).le,smul_eq_mul]
  apply integral_mono
  · exact ((kernel_cont (prod_rad hr ht) a unitMark).mul (approx_cont ht a hx)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · exact (continuous_const.mul ((W_continuous a ht x).mul (kernel_cont hr a unitMark))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  intro z
  have he : W a t x z = approx a t z x := by simp [W,time,radial,hx,approx]
  simp only [he]
  linarith [mul_le_mul_of_nonneg_right (compare_reg hr ht a z)
    (show 0 ≤ approx a t z x from (exp_pos _).le)]

def markedMass {a : ℝ} (ha : 0 < a) (hb : a < 2) (x : Ω) :=
  (sub_inserted ha hb x).real univ

theorem marked_meas {a : ℝ} (ha : 0 < a) (hb : a < 2) : Measurable (markedMass ha hb) :=
  ((Measure.measurable_coe MeasurableSet.univ).comp (sub_inserted_measurable ha hb)).ennreal_toReal

theorem marked_pos {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    ∀ᵐ x ∂Pstd, 0 < markedMass ha hb x :=
  (sub_finite_positive ha hb).mono fun _ h => ENNReal.toReal_pos h.1.ne' h.2.1.ne

def invConstant (a : ℝ) := expense a 2 * expense a 6

theorem palm_limit_le {a r : ℝ} (ha : 0 < a) (hb : a < 2) (hr : r ∈ Irad) :
    ∀ᵐ x ∂Pstd, expense a 2 * value (sub_limit ha hb x) (fixedTest a r hr) ≤
      invConstant a * markedMass ha hb x := by
  filter_upwards [sub_atomless ha hb,sub_integrable_insertion ha hb] with x hx hi
  let μ : Measure B := sub_limit ha hb x
  have he : markedMass ha hb x = ∫ z, insertion a z ∂μ := by
    rw [markedMass,Measure.real,sub_inserted,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun _ => (exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg (fun z => (show 0 ≤ insertion a z from (exp_pos _).le)))]
  rw [he,invConstant,mul_assoc,← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (expense_pos _ _).le
  apply integral_mono_ae (int_test _ _) (hi.const_mul _)
  have hz : ∀ᵐ z ∂μ, z.val^3 ≠ 1 := by
    simpa only [ae_iff,not_ne_iff] using (marks_finite.countable.measure_zero μ)
  exact hz.mono fun z h => compare_ins hr a z h

end DiskDet.TripleAction

end
end

/-! ## RadialPalmAverage -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 230000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdRadialPalmLawInRadialPalmAverage : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountRadialPalmLawInRadialPalmAverage : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! One-point Palm identity with the observation and insertion
taken at distinct radii. The test is any nonnegative measurable function. -/

theorem palm_test {r t : ℝ} (hr : r ∈ Irad) (ht : t ∈ Irad) (a : ℝ)
    (w : B) {F : ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, F (palmMass a r t w x) ∂Pstd) =
      ∫⁻ x, ENNReal.ofReal (approx a r w x) * F (mass mCircle a t x) ∂Pstd := by
  rw [← lintegral_map hf (palm_meas ..),← palm_law hr ht a w,lintegral_map hf (raw_meas ..),
    lintegral_withDensity_eq_lintegral_mul _ (bias_meas a (ray r w))
      (g := fun x => F (mass mCircle a t x)) (hf.comp (raw_meas ..))]
  exact lintegral_congr fun x => congrArg (· * F (mass mCircle a t x)) (ray_bias hr a w x)

theorem palm_average {r t : ℝ} (hr : r ∈ Irad) (ht : t ∈ Irad) (a : ℝ)
    (w : B) {F : ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, F (palmMass a r t w x) ∂Pstd) =
      ∫⁻ x, ENNReal.ofReal (mass mCircle a r x) * F (mass mCircle a t x) ∂Pstd := by
  have h (z : B) : (∫⁻ x, F (palmMass a r t w x) ∂Pstd) =
      ∫⁻ x, ENNReal.ofReal (approx a r z x) * F (mass mCircle a t x) ∂Pstd := by
    rw [← palm_test hr ht a z hf,← lintegral_map hf (palm_meas a r t w),
      palm_rotation hr ht a w z,lintegral_map hf (palm_meas a r t z)]
  have h' := lintegral_congr (μ := mCircle) h
  have hm : Measurable (fun p : B × Ω =>
      ENNReal.ofReal (approx a r p.1 p.2) * F (mass mCircle a t p.2)) :=
    (measurable_approx a r).ennreal_ofReal.mul (hf.comp ((raw_meas ..).comp measurable_snd))
  rw [lintegral_const,measure_univ,mul_one,lintegral_lintegral_swap hm.aemeasurable] at h'
  refine h'.trans (lintegral_congr_ae ?_)
  filter_upwards [(integrable_approx mCircle a hr).prod_left_ae] with x hx
  have ha : Measurable (fun z => approx a r z x) := by
    simpa only [Function.comp_def] using
      (measurable_approx a r).comp (measurable_prodMk_right (y := x))
  rw [lintegral_mul_const _ ha.ennreal_ofReal]
  exact congrArg (· * F (mass mCircle a t x))
    (ofReal_integral_eq_lintegral_ofReal hx (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm

end DiskDet.TripleAction

end
end

/-! ## RadialResolvent -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 195000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdRadialPalmAverage : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountRadialPalmAverage : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! The normalized one-point insertion has bounded regularized inverse
mass when both radii are close enough to one. This only uses L¹ Cauchy. -/
def invTest (ε : ℝ) (s : ℝ) := (ENNReal.ofReal ε + ENNReal.ofReal s)⁻¹

theorem inv_meas (ε : ℝ) : Measurable (invTest ε) :=
  (measurable_const.add measurable_id.ennreal_ofReal).inv

theorem inv_cont (ε : ℝ) : Continuous (invTest ε) := by
  exact ((continuous_const (y := ENNReal.ofReal ε)).add ENNReal.continuous_ofReal).inv

theorem inv_product {ε : ℝ} (he : 0 < ε) (s t : ℝ) :
    ENNReal.ofReal s * invTest ε t ≤ 1 + ENNReal.ofReal (dist s t)*(ENNReal.ofReal ε)⁻¹ := by
  have h : s ≤ t + dist s t := by rw [Real.dist_eq]; linarith [le_abs_self (s-t)]
  have h1 := (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le
  refine (mul_le_mul_right' h1 _).trans ?_
  rw [add_mul,invTest]
  refine add_le_add ?_ (mul_le_mul_left' (ENNReal.inv_le_inv.mpr le_self_add) _)
  refine (mul_le_mul_right' (show ENNReal.ofReal t ≤ ENNReal.ofReal ε + ENNReal.ofReal t
    from le_add_self) _).trans ?_
  exact ENNReal.mul_inv_cancel
    (ne_of_gt ((ENNReal.ofReal_pos.mpr he).trans_le le_self_add))
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) |>.le

theorem palm_inverse {r t ε : ℝ} (hr : r ∈ Irad) (ht : t ∈ Irad) (a : ℝ)
    (w : B) (he : 0 < ε) (h : dist (rawOne mCircle a r hr) (rawOne mCircle a t ht) ≤ ε) :
    (∫⁻ x, invTest ε (palmMass a r t w x) ∂Pstd) ≤ 2 := by
  rw [palm_average hr ht a w (inv_meas _)]
  let D := fun x => dist (mass mCircle a r x) (mass mCircle a t x)
  have hi : Integrable D Pstd := by
    simpa only [D,dist_eq_norm,Pi.sub_apply] using ((mass_int mCircle a hr).sub (mass_int mCircle a ht)).norm
  have hd : (∫ x, D x ∂Pstd) ≤ ε := by
    rw [L1.dist_eq_integral_dist] at h
    refine le_trans (integral_congr_ae ?_).le h
    filter_upwards [(mass_int mCircle a hr).coeFn_toL1,
      (mass_int mCircle a ht).coeFn_toL1] with x hx hy
    exact congrArg₂ dist hx.symm hy.symm
  have hn : (∫⁻ x, ENNReal.ofReal (D x) ∂Pstd) ≤ ENNReal.ofReal ε := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => dist_nonneg)]
    exact ENNReal.ofReal_le_ofReal hd
  refine le_trans (lintegral_mono (μ := Pstd) (fun x =>
    inv_product he (mass mCircle a r x) (mass mCircle a t x))) ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_mul_const _ ((raw_meas a r).dist (raw_meas a t)).ennreal_ofReal]
  refine (add_le_add le_rfl (mul_le_mul_right' hn _)).trans ?_
  rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr he).ne' ENNReal.ofReal_ne_top]
  norm_num

theorem exists_radius {a ε : ℝ} (ha : 0 < a) (hb : a < 2) (he : 0 < ε) (w : B) :
    ∃ r ∈ Irad, ∀ᶠ n : ℕ in atTop,
      (∫⁻ x, invTest ε (palmMass a r (radiusAt n) w x) ∂Pstd) ≤ 2 := by
  have hr (n) : radiusAt n ∈ Irad := ⟨r_nonneg n,r_lt n⟩
  obtain ⟨Y,h⟩ := subcritical_L1 mCircle ha hb (major_integrable ha hb)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (h radiusAt hr radius_limit).cauchySeq ε he
  refine ⟨radiusAt N,hr N,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact palm_inverse (hr N) (hr n) a w he (hN N le_rfl n hn).le

end DiskDet.TripleAction

end
end

/-! ## PalmInverseMoment -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 230000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdInsertionComparison : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountInsertionComparison : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! A negative first moment for three-mark subcritical circle chaos.
Only bounded continuous kernels are tested against weak convergence.
The reciprocal is regularized before either cutoff is removed. -/
open RadialWeak
local instance inverseCompact : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

theorem inv_anti (ε : ℝ) {s t : ℝ} (h : s ≤ t) : invTest ε t ≤ invTest ε s :=
  ENNReal.inv_le_inv.mpr (add_le_add le_rfl (ENNReal.ofReal_le_ofReal h))

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem inverse_regular {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ x, invTest ε (invConstant a * markedMass ha hb x) ∂Pstd) ≤ 2 := by
  obtain ⟨r,hr,hr'⟩ := exists_radius ha hb hε unitMark
  have ht (i) : radiusAt i ∈ Irad := ⟨r_nonneg i,r_lt i⟩
  obtain ⟨k,hk,h⟩ := sub_converges ha hb radiusAt ht radius_limit id strictMono_id
  let F := fun n x => invTest ε (palmMass a r (radiusAt (k n)) unitMark x)
  have hm (n) : Measurable (F n) := (inv_meas ε).comp (palm_meas ..)
  refine le_trans (b := ∫⁻ x, liminf (fun n => F n x) atTop ∂Pstd) ?_
    ((lintegral_liminf_le hm).trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [regular_ae,h,palm_limit_le ha hb hr] with x hx hl hle
    let g := fixedTest a r hr
    have htest : Tendsto (fun n => value (cutoff a (radiusAt (k n)) (ht (k n)) x) g)
        atTop (𝓝 (value (sub_limit ha hb x) g)) :=
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hl
        (BoundedContinuousFunction.mkOfCompact g)
    have he := (inv_cont ε).continuousAt.tendsto.comp (htest.const_mul (expense a 2))
    refine (inv_anti ε hle).trans (he.liminf_eq.ge.trans (liminf_le_liminf ?_))
    exact Eventually.of_forall fun n => inv_anti ε (palm_cutoff_le hr (ht (k n)) a hx)
  · refine le_trans (liminf_le_liminf (v := fun _ : ℕ => (2 : ℝ≥0∞)) ?_)
      (by rw [liminf_const])
    exact hk.tendsto_atTop.eventually hr'

theorem inverse_bound :
    (∫⁻ x, (ENNReal.ofReal (invConstant a * markedMass ha hb x))⁻¹ ∂Pstd) ≤ 2 := by
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  let F := fun n x => invTest (ε n) (invConstant a * markedMass ha hb x)
  have hm (n) : Measurable (F n) :=
    (inv_meas _).comp (measurable_const.mul (marked_meas ha hb))
  refine le_trans (b := ∫⁻ x, liminf (fun n => F n x) atTop ∂Pstd) ?_
    ((lintegral_liminf_le hm).trans ?_)
  · apply lintegral_mono
    intro x
    have h := ((ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat).add
      (tendsto_const_nhds (x := ENNReal.ofReal (invConstant a * markedMass ha hb x)))).inv
    rw [ENNReal.ofReal_zero,zero_add] at h
    exact h.liminf_eq.ge
  · refine le_trans (liminf_le_liminf (v := fun _ : ℕ => (2 : ℝ≥0∞)) ?_)
      (by rw [liminf_const])
    exact Eventually.of_forall fun n => inverse_regular ha hb (show 0 < ε n by unfold ε;positivity)

theorem sub_inverse_integrable :
    Integrable (fun x => (markedMass ha hb x)⁻¹) Pstd := by
  have hc : 0 < invConstant a := mul_pos (expense_pos ..) (expense_pos ..)
  refine ⟨(marked_meas ha hb).inv.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt ?_ (show ENNReal.ofReal (invConstant a) * 2 < ∞ by finiteness)
  refine le_trans ?_ (mul_le_mul_left' (inverse_bound ha hb) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [marked_pos ha hb] with x hx
  rw [Real.enorm_of_nonneg (inv_pos.mpr hx).le, ENNReal.ofReal_inv_of_pos hx,
    ENNReal.ofReal_mul hc.le,ENNReal.mul_inv
      (Or.inl (ENNReal.ofReal_pos.mpr hc).ne') (Or.inl ENNReal.ofReal_ne_top),
    ← mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top,
    one_mul]

end DiskDet.TripleAction

end
end

/-! ## MarkedRadialMoments -/
section
/-!
# Higher moments of the three-mark radial perimeter

For n integration points, adjoin one vertex for the insertion. The sum of
the logarithmic weights of the n+1 stars counts every edge twice. Bounding
the exponential by the sum over stars raises the individual singularity
exponent to (n+1) a² / 4. Every leaf can then be integrated separately.
-/
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.MarkedRadial
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
local notation "Pstd" => Loops.coordinateLaw 1
local notation "B" => UniformEmbedding.Boundary
local notation "Ω" => (ℕ → ℝ)
local notation "I" => Set.Ico (0 : ℝ) 1
set_option maxHeartbeats 900000
variable {a r : ℝ} {n : ℕ}


local instance : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

local instance : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

abbrev samples (n : ℕ) := Measure.pi (fun _ : Fin n => mCircle)

def factor (a r : ℝ) (x : Ω) (z : B) := W a r x z * insertion a z

theorem factor_pos (a r : ℝ) (x : Ω) (z : B) : 0 < factor a r x z :=
  mul_pos (W_pos _ _ _ _) (exp_pos _)

def mark (a : ℝ) (z : B) := -(a^2/2) * log ‖1 - z.val ^ 3‖
def edge (a r : ℝ) (z w : B) := -(a^2/2) * log ‖w.val - ((r*r : ℝ) : ℂ) * z.val‖

def row (a r : ℝ) (z : Fin (n+1) → B) (i : Fin (n+1)) :=
  ∑ j : Fin n, edge a r (z i) (z (i.succAbove j))

def energy (a r : ℝ) (z : Fin (n+1) → B) :=
  (∑ i, mark a (z i)) + (∑ i, row a r z i) / 2

/-- A finite-dimensional Gaussian computation before taking the cutoff limit. -/
theorem joint_moment (a : ℝ) (hr : r ∈ I) (z : Fin (n+1) → B) :
    (∫ x, ∏ i, factor a r x (z i) ∂Pstd) = exp (energy a r z) := by
  let p := fun i => (r : ℂ) * (z i).val
  have hp : ∀ i ∈ Finset.univ, ‖p i‖ < 1 :=
    fun i _ => (radial_norm hr.1 (z i)).trans_lt hr.2
  have law := field_linear_gaussian Finset.univ (fun _ => 1) p hp
  have var := linear_variance Finset.univ (fun _ => 1) p hp
  have pos := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (0 : ℝ)))
    var.tendsto_sum_nat (fun m => Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have h := mgf_gaussianReal law (a/2)
  rw [Real.coe_toNNReal _ pos] at h
  simp only [one_mul,zero_mul,zero_add] at h
  let d := time r
  have he (i) : (∑ j, K (p i) (p j)) * (a/2)^2 / 2 =
      a^2 * d / 4 + row a r z i / 2 := by
    rw [Fin.sum_univ_succAbove _ i,add_mul,add_div,diagonal (hp i (Finset.mem_univ _)),
      show ‖p i‖ = r from radial_norm hr.1 _,Finset.sum_mul,Finset.sum_div,row,Finset.sum_div]
    congr 1
    · unfold d time; ring
    · apply Finset.sum_congr rfl
      intro j _
      unfold K p edge
      rw [chord]
      ring
  let c := ∑ i, (mark a (z i) - a^2 * d / 4)
  calc
    _ = mgf (fun x => ∑ i, field x (p i)) Pstd (a/2) * exp c := by
      rw [mgf,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [regular_ae] with x hx
      rw [← exp_add, Finset.mul_sum,show c = ∑ i, (mark a (z i) - a^2 * d / 4) from rfl,← Finset.sum_add_distrib,exp_sum]
      apply Finset.prod_congr rfl
      intro i _
      unfold factor W weight insertion mark
      rw [radial_eq hx hr,← exp_add]
      unfold p d
      congr 1
      ring
    _ = _ := by
      rw [h,← exp_add,Finset.sum_mul,Finset.sum_div]
      simp_rw [he]
      unfold c energy
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div _ (row a r z) 2]
      congr 1
      ring

def star (b r : ℝ) (z : Fin (n+1) → B) (i : Fin (n+1)) :=
  insertion b (z i) * ∏ j : Fin n, kernel b (r*r) (z i,z (i.succAbove j))

theorem star_pos (b r : ℝ) (z : Fin (n+1) → B) (i : Fin (n+1)) :
    0 < star b r z i :=
  mul_pos (exp_pos _) (Finset.prod_pos fun _ _ => exp_pos _)

theorem star_bound {b : ℝ} (hb : b^2 = ((n:ℝ)+2)/2*a^2) (r : ℝ) (z : Fin (n+1) → B) :
    exp (energy a r z) ≤ (∏ i, insertion b (z i)) + ∑ i, star b r z i := by
  let d : ℝ := ((n:ℝ)+2)/2
  have h₁ (w) : insertion b w = exp (d * mark a w) := by
    unfold insertion mark d; rw [hb]; congr 1; ring
  have h₂ (w v) : kernel b (r*r) (w,v) = exp (d * edge a r w v) := by
    unfold kernel edge d; rw [hb]; congr 1; ring
  have h₃ (i) : star b r z i = exp (d * (mark a (z i) + row a r z i)) := by
    simp_rw [star,h₁,h₂,← exp_sum,← exp_add,row,mul_add,Finset.mul_sum]
  have h₄ : (∏ i, insertion b (z i)) = exp (d * ∑ i, mark a (z i)) := by
    simp_rw [h₁,← exp_sum,Finset.mul_sum]
  rw [h₄]
  by_cases ht : energy a r z ≤ d * ∑ i, mark a (z i)
  · exact (exp_le_exp.mpr ht).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => (star_pos _ _ _ i).le))
  have hex : ∃ i, energy a r z ≤ d * (mark a (z i) + row a r z i) := by
    by_contra! hc
    have h := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hc i)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
    unfold energy d at h ht
    linarith
  obtain ⟨i,hi⟩ := hex
  have hh := exp_le_exp.mpr hi
  rw [← h₃ i] at hh
  exact hh.trans ((Finset.single_le_sum (f := star b r z)
    (fun j _ => (star_pos _ _ _ j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (exp_pos _).le))

def rowCost (b : ℝ) := exp (b^2/2 * log 2) *
  (((ENNReal.ofReal (2*π))⁻¹).toReal * (∫ x in -π..π, angular b x))

theorem row_estimate {b : ℝ} (hb : b^2 < 2) (r : ℝ) :
    ∀ᵐ z ∂mCircle, Integrable (fun w => kernel b (r*r) (z,w)) mCircle ∧
    (∫ w, kernel b (r*r) (z,w) ∂mCircle) ≤ rowCost b := by
  have hi := (integrable_prod_iff (measurable_kernel b 1).aestronglyMeasurable).mp (circle_energy hb)
  filter_upwards [hi.1] with z hz
  have hm (u) : Measurable (fun w => kernel b u (z,w)) :=
    (measurable_kernel b u).comp (measurable_const.prodMk measurable_id)
  have hle : ∀ᵐ w ∂mCircle, ‖kernel b (r*r) (z,w)‖ ≤ exp (b^2/2 * log 2) * kernel b 1 (z,w) := by
    filter_upwards [show ∀ᵐ w ∂mCircle, w ≠ z by rw [ae_iff]; simp] with w hw
    exact dominated b (mul_self_nonneg r) (z,w) hw
  have hi' := hz.const_mul (exp (b^2/2 * log 2))
  have hf := hi'.mono' (hm (r*r)).aestronglyMeasurable hle
  refine ⟨hf,(integral_mono_ae hf hi' (hle.mono fun w h => (le_abs_self _).trans h)).trans ?_⟩
  rw [rowCost, integral_const_mul, mCircle, integral_smul_measure, smul_eq_mul,
    arc, integral_map measurable_point.aemeasurable (hm 1).aestronglyMeasurable]
  simp only [angular_shift]
  rw [← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    intervalIntegral.integral_comp_sub_right]
  have he : (∫ x in -π..π, angular b x) = ∫ x in -π - z.val.arg..π - z.val.arg, angular b x := by
    simpa only [show -π + 2*π = π by ring, show -π - z.val.arg + 2*π = π - z.val.arg by ring]
      using (angular_periodic b).intervalIntegral_add_eq (-π) (-π - z.val.arg)
  rw [he]

theorem power_product (n : ℕ) {f : B → ℝ} (hf : Integrable f mCircle)
    (hp : ∀ z, 0 ≤ f z) :
    (∫⁻ z, ENNReal.ofReal (∏ i, f (z i)) ∂samples n) =
      ENNReal.ofReal ((∫ z, f z ∂mCircle)^n) := by
  have hi : Integrable (fun z : Fin n → B => ∏ i, f (z i)) (samples n) :=
    Integrable.fintype_prod (f := fun _ => f) (fun _ => hf)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z =>
    Finset.prod_nonneg fun _ _ => hp _),samples,integral_fintype_prod_eq_pow,Fintype.card_fin]

def starCost (b : ℝ) (n : ℕ) :=
  (∫⁻ z, ENNReal.ofReal (insertion b z) ∂mCircle) * ENNReal.ofReal (rowCost b ^ n)

theorem star_integral {b : ℝ} (hb : b^2 < 2) (r : ℝ) (i : Fin (n+1)) :
    (∫⁻ z, ENNReal.ofReal (star b r z i) ∂samples (n+1)) ≤ starCost b n := by
  let F : B × (Fin n → B) → ℝ≥0∞ := fun p => ENNReal.ofReal
    (insertion b p.1 * ∏ j, kernel b (r*r) (p.1,p.2 j))
  have hm : Measurable F := by
    apply Measurable.ennreal_ofReal
    apply ((measurable_insertion b).comp measurable_fst).mul
    apply Finset.measurable_fun_prod
    intro j _
    exact (measurable_kernel b _).comp (measurable_fst.prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  have he := (measurePreserving_piFinSuccAbove (fun _ => mCircle) i).lintegral_comp hm
  change (∫⁻ z, F ((MeasurableEquiv.piFinSuccAbove (fun _ => B) i) z) ∂samples (n+1)) ≤ _
  rw [he,lintegral_prod F hm.aemeasurable,starCost,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [row_estimate hb r] with z hz
  dsimp only [F]
  simp_rw [ENNReal.ofReal_mul (show 0 ≤ insertion b z from (exp_pos _).le)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    power_product n hz.1 (fun _ => (exp_pos _).le)]
  exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) hz.2 n)) _

def budget (b : ℝ) (n : ℕ) :=
  ENNReal.ofReal ((∫ z, insertion b z ∂mCircle)^(n+1)) +
    ∑ _ : Fin (n+1), starCost b n

theorem budget_finite {b : ℝ} (hb : b^2 < 2) (n : ℕ) : budget b n ≠ ⊤ := by
  have h : (∫⁻ z, ENNReal.ofReal (insertion b z) ∂mCircle) ≠ ⊤ :=
    (insertion_integrable hb).lintegral_lt_top.ne
  unfold budget starCost
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.sum_ne_top.mpr
    (fun _ _ => ENNReal.mul_ne_top h ENNReal.ofReal_ne_top)⟩

theorem energy_integral {b : ℝ} (hb : b^2 < 2) (he : b^2 = ((n:ℝ)+2)/2*a^2) (r : ℝ) :
    (∫⁻ z, ENNReal.ofReal (exp (energy a r z)) ∂samples (n+1)) ≤ budget b n := by
  have hm (i : Fin (n+1)) : Measurable (fun z => ENNReal.ofReal (star b r z i)) := by
    apply Measurable.ennreal_ofReal
    apply ((measurable_insertion b).comp (measurable_pi_apply i)).mul
    apply Finset.measurable_fun_prod
    intro j _
    exact (measurable_kernel b _).comp
      ((measurable_pi_apply i).prodMk (measurable_pi_apply (i.succAbove j)))
  have hroot : Measurable (fun z : Fin (n+1) → B => ENNReal.ofReal (∏ i, insertion b (z i))) :=
    (Finset.measurable_fun_prod _ fun i _ => (measurable_insertion b).comp
      (measurable_pi_apply i)).ennreal_ofReal
  refine le_trans (b := (∫⁻ z, ENNReal.ofReal (∏ i, insertion b (z i)) +
    ∑ i, ENNReal.ofReal (star b r z i) ∂samples (n+1))) (lintegral_mono ?_) ?_
  · intro z
    have h := ENNReal.ofReal_le_ofReal (star_bound he r z)
    have h₁ : 0 ≤ ∏ i, insertion b (z i) := Finset.prod_nonneg fun _ _ => (exp_pos _).le
    have h₂ (i) (_ : i ∈ Finset.univ) : 0 ≤ star b r z i := (star_pos _ _ _ i).le
    rw [ENNReal.ofReal_add h₁ (Finset.sum_nonneg h₂), ENNReal.ofReal_sum_of_nonneg h₂] at h
    exact h
  · rw [lintegral_add_left hroot,lintegral_finset_sum _ (fun i _ => hm i),
      power_product _ (insertion_integrable hb) (fun _ => (exp_pos _).le)]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => star_integral hb r i)

def lengthAt (a r : ℝ) (x : Ω) := ∫ z, factor a r x z ∂mCircle

theorem factor_meas (a r : ℝ) : Measurable (Function.uncurry (factor a r)) := by
  have hm := radial_measurable r
  exact ((measurable_const.mul hm).sub measurable_const).exp.mul
    ((measurable_insertion a).comp measurable_snd)

theorem factor_integrable (ha : a^2 < 2) (hr : r ∈ I) (x : Ω) :
    Integrable (factor a r x) mCircle := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (W_continuous a hr x).continuousOn
  exact (insertion_integrable ha).bdd_mul (W_continuous a hr x).aestronglyMeasurable ⟨C,fun z => hC z trivial⟩

theorem lengthAt_meas (a r : ℝ) : Measurable (lengthAt a r) :=
  (factor_meas a r).stronglyMeasurable.integral_prod_right.measurable

theorem lengthAt_nonneg (a r : ℝ) (x : Ω) : 0 ≤ lengthAt a r x :=
  integral_nonneg fun z => (factor_pos a r x z).le

theorem product_meas {Y : Type*} [MeasurableSpace Y] {F : Ω → Y → ℝ}
    (h : Measurable (Function.uncurry F)) (m : ℕ) :
    Measurable (fun p : Ω × (Fin m → Y) => ENNReal.ofReal (∏ i, F p.1 (p.2 i))) := by
  apply Measurable.ennreal_ofReal
  apply Finset.measurable_fun_prod
  intro i _
  let g : Ω × (Fin m → Y) → Ω × Y := fun p => (p.1,p.2 i)
  have hg : Measurable g := measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact h.comp hg

set_option maxHeartbeats 400000 in
/-- Exact integer moment at a common radius, with all three insertions. -/
theorem lengthAt_moment (ha : a^2 < 2) (hr : r ∈ I) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (lengthAt a r x ^ (n+1)) ∂Pstd) =
    (∫⁻ z, ENNReal.ofReal (exp (energy a r z)) ∂samples (n+1)) := by
  have hm := product_meas (factor_meas a r) (n+1)
  unfold lengthAt
  have he (x : Ω) := power_product (n+1) (factor_integrable ha hr x) (fun z => (factor_pos a r x z).le)
  simp_rw [← he]
  rw [lintegral_lintegral_swap (f := fun (x : Ω) (z : Fin (n+1) → B) => ENNReal.ofReal (∏ i, factor a r x (z i))) hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards with z
  have hi := Integrable.of_integral_ne_zero ((joint_moment a hr z).trans_ne (exp_pos _).ne')
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x => ∏ i, factor a r x (z i)) hi (ae_of_all _ fun x =>
    Finset.prod_nonneg fun i _ => (factor_pos a r x (z i)).le),joint_moment a hr]

theorem lengthAt_converges (ha : a^2 < 2) (v : ℕ → ℝ) (hv : ∀ n, v n ∈ I)
    (hl : Tendsto v atTop (𝓝 1)) :
    TendstoInMeasure Pstd (fun n => lengthAt a (v n)) atTop (perimeter ha) := by
  have hh := integral_convergence ha (measurable_insertion a) (insertion_integrable ha) v hv hl
  have he (n : ℕ) (x : Ω) :
      (∫ z, insertion a z ∂(cutoff a (v n) (hv n) x : Measure B)) = lengthAt a (v n) x := by
    change (∫ z, insertion a z ∂mCircle.withDensity (fun z => ENNReal.ofReal (W a (v n) x z))) = _
    rw [integral_withDensity_eq_integral_toReal_smul
      (W_continuous a (hv n) x).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with z
    rw [ENNReal.toReal_ofReal (W_pos _ _ _ _).le,smul_eq_mul]
    rfl
  have hf (x : Ω) : (∫ z, insertion a z ∂(limit ha x : Measure B)) = perimeter ha x := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := insertion a) (ae_of_all _ fun _ => (exp_pos _).le)
      (measurable_insertion a).aestronglyMeasurable,perimeter,Measure.real,inserted,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simpa only [he,hf] using hh

/-- All positive integer moments below the marked singularity threshold. -/
theorem integer_moment (ha : a^2 < 2) (n : ℕ) (hn : ((n:ℝ)+2)*a^2 < 4) :
    Integrable (fun x => perimeter ha x ^ (n+1)) Pstd := by
  let b := √(((n:ℝ)+2)/2*a^2)
  have he : b^2 = ((n:ℝ)+2)/2*a^2 := Real.sq_sqrt (by positivity)
  have hb : b^2 < 2 := by linarith
  let v := fun k : ℕ => 1 - 1 / ((k:ℝ) + 1)
  have hv (k : ℕ) : v k ∈ I := by
    constructor
    · exact sub_nonneg.mpr (div_le_one_of_le₀ (by simp) (by positivity))
    · exact sub_lt_self _ (by positivity)
  have hl : Tendsto v atTop (𝓝 1) := by
    simpa [v] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨s,_,hs⟩ := (lengthAt_converges ha v hv hl).exists_seq_tendsto_ae
  let f (k : ℕ) (x : Ω) := ENNReal.ofReal (lengthAt a (v (s k)) x ^ (n+1))
  have hm (k) : Measurable (f k) :=
    ((lengthAt_meas a _).pow_const (n+1)).ennreal_ofReal
  have hle (k) : (∫⁻ x, f k x ∂Pstd) ≤ budget b n :=
    (lengthAt_moment ha (hv _) n).trans_le (energy_integral hb he _)
  have hfin : (∫⁻ x, ENNReal.ofReal (perimeter ha x ^ (n+1)) ∂Pstd) ≠ ⊤ := by
    have h := lintegral_liminf_le (μ := Pstd) hm
    have h' := h.trans (liminf_le_of_frequently_le' (Eventually.of_forall hle).frequently)
    refine ne_top_of_le_ne_top (budget_finite hb n) (le_trans (lintegral_mono_ae ?_) h')
    filter_upwards [hs] with x hx
    exact (ENNReal.tendsto_ofReal (hx.pow (n+1))).liminf_eq.symm.le
  have hmeas : Measurable (perimeter ha) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp (inserted_measurable ha)).ennreal_toReal
  refine (integrable_toReal_of_lintegral_ne_top
    ((hmeas.pow_const (n+1)).ennreal_ofReal.aemeasurable) hfin).congr ?_
  filter_upwards with x
  exact ENNReal.toReal_ofReal (pow_nonneg (show 0 ≤ perimeter ha x from ENNReal.toReal_nonneg) _)

/-- Integrability and strict positivity of the exact three-mark tilt. -/
theorem perimeter_moment (ha : a^2 < 2) (hp : 0 < a^2) :
    Integrable (fun x => perimeter ha x ^ (4/a^2 - 2)) Pstd ∧
      0 < ∫ x, perimeter ha x ^ (4/a^2 - 2) ∂Pstd := by
  let p := 4/a^2 - 2
  have hpos : 0 < p := sub_pos.mpr ((lt_div_iff₀ hp).mpr (by linarith))
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hpos).ne'
  have hup := Nat.ceil_lt_add_one hpos.le
  have hlo := Nat.le_ceil p
  rw [hn] at hup hlo
  push_cast at hup hlo
  have he : ((n:ℝ)+2)*a^2 < 4 := by
    apply (lt_div_iff₀ hp).mp
    unfold p at hup
    linarith
  have hi := integer_moment ha n he
  have hm : Measurable (perimeter ha) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp (inserted_measurable ha)).ennreal_toReal
  have hI : Integrable (fun x => perimeter ha x ^ p) Pstd := by
    apply (hi.add (integrable_const (1 : ℝ))).mono' (hm.pow_const p).aestronglyMeasurable
    filter_upwards with x
    have hx : 0 ≤ perimeter ha x := ENNReal.toReal_nonneg
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _)]
    rcases le_total (perimeter ha x) 1 with h | h
    · exact (Real.rpow_le_one hx h hpos.le).trans (le_add_of_nonneg_left (pow_nonneg hx _))
    · have hn' : p ≤ ((n+1 : ℕ) : ℝ) := by simpa using hlo
      exact (Real.rpow_le_rpow_of_exponent_le h hn').trans
        (by rw [Real.rpow_natCast]; exact le_add_of_nonneg_right zero_le_one)
  refine ⟨hI, ?_⟩
  have hplus : ∀ᵐ x ∂Pstd, 0 < perimeter ha x ^ p := by
    filter_upwards [finite_positive ha] with x hx
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hx.1.ne' hx.2.1.ne) _
  apply lt_of_le_of_ne (integral_nonneg_of_ae (hplus.mono fun _ h => h.le))
  intro h0
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hplus.mono fun _ h => h.le) hI).mp h0.symm
  obtain ⟨x,hx,heq⟩ := (hplus.and hz).exists
  exact hx.ne' heq

variable (ha : a^2 < 2)

theorem normalizer (hl : 0 < a^2) :
      (∫⁻ x, (((perimeter ha x).toNNReal ^ (4 / a^2 - 2) : NNReal) : ℝ≥0∞) ∂Pstd) =
        ENNReal.ofReal (∫ x, (perimeter ha x) ^ (4 / a^2 - 2) ∂Pstd) := by
  have hi := (perimeter_moment ha hl).1
  have hnn (x : Ω) : 0 ≤ perimeter ha x := ENNReal.toReal_nonneg
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => Real.rpow_nonneg (hnn x) _)]
  apply lintegral_congr_ae
  filter_upwards with x
  rw [ENNReal.ofReal, Real.toNNReal_rpow_of_nonneg (hnn x)]

theorem tilt_is_probability (hl : 0 < a^2) : IsProbabilityMeasure (tilted ha) := by
  have hp := (perimeter_moment ha hl).2
  have hm : Measurable (perimeter ha) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp (inserted_measurable ha)).ennreal_toReal
  have he := normalizer ha hl
  exact DiskDet.Boundary.perimeterBias_isProbability _ hm.real_toNNReal a
    (he.symm ▸ (ENNReal.ofReal_pos.mpr hp).ne') (he.symm ▸ ENNReal.ofReal_ne_top)

theorem density_bounds (hl : 0 < a^2) :
    ∀ᵐ x ∂Pstd, bias ha x ≠ 0 ∧ bias ha x ≠ ⊤ := by
  have hp := (perimeter_moment ha hl).2
  have he := normalizer ha hl
  filter_upwards [finite_positive ha] with x hx
  have h0 : 0 < (perimeter ha x).toNNReal :=
    Real.toNNReal_pos.mpr (ENNReal.toReal_pos hx.1.ne' hx.2.1.ne)
  unfold bias DiskDet.Boundary.perimeterBias DiskDet.Boundary.normalize
  rw [he]
  exact ⟨(ENNReal.div_pos_iff.mpr ⟨ENNReal.coe_ne_zero.mpr (NNReal.rpow_pos h0).ne',
    ENNReal.ofReal_ne_top⟩).ne', ENNReal.div_ne_top ENNReal.coe_ne_top (ENNReal.ofReal_pos.mpr hp).ne'⟩

theorem tilt_equivalent (hl : 0 < a^2) : ae (tilted ha) = ae Pstd := by
  exact le_antisymm (withDensity_absolutelyContinuous _ _).ae_le
    (withDensity_absolutelyContinuous' (measurable_bias ha).aemeasurable
      ((density_bounds ha hl).mono fun _ h => h.1)).ae_le

theorem reweight (hl : 0 < a^2) {b : ℝ} (hb : b^2 < 2) :
    (tilted ha).withDensity (fun x => bias hb x / bias ha x) = tilted hb :=
  DiskDet.Boundary.ratio_reweights _ (measurable_bias ha) (measurable_bias hb)
    ((density_bounds ha hl).mono fun _ h => h.1) ((density_bounds ha hl).mono fun _ h => h.2)

theorem split_reweight (hl : 0 < a^2) {b : ℝ} (hb : b^2 < 2)
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    {w : Y → ℝ≥0∞} (hw : Measurable w) :
    ((tilted ha).prod ν).withDensity (fun p => (bias hb p.1 / bias ha p.1) * w p.2) =
      (tilted hb).prod (ν.withDensity w) :=
  DiskDet.Boundary.split_weight _ _ (measurable_bias ha) (measurable_bias hb) hw
    ((density_bounds ha hl).mono fun _ h => h.1) ((density_bounds ha hl).mono fun _ h => h.2)

/-- Both measures in this change of law are probability measures. -/
theorem reweight_probabilities (hl : 0 < a^2) {b : ℝ} (hb : b^2 < 2) (hlb : 0 < b^2) :
    IsProbabilityMeasure (tilted ha) ∧ IsProbabilityMeasure (tilted hb) ∧
    (tilted ha).withDensity (fun x => bias hb x / bias ha x) = tilted hb :=
  ⟨tilt_is_probability ha hl, tilt_is_probability hb hlb, reweight ha hl hb⟩

end DiskDet.MarkedRadial
end

end
