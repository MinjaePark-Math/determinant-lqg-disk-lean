import DiskDet.PalmVisitCircle

/-! ## PalmVisitFree -/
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
local instance bCountPalmVisitFree : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitFree : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitFree : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitFree : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change

variable (A : SmoothBasis)

def whole (ω : FreeSample) := freeBulk A ω + freeHarmonic ω

theorem whole_coordinates :
    ∀ᵐ ω ∂freeSource, ∀ c : ℝ,
      coordinates A (whole A ω + c • oneImage) = ((ω.1,ω.2),c) := by
  have hb := bulk_ae A (by norm_num : (0:ℝ) < 1)
  rw [TwoCharge.standard_source] at hb
  unfold freeSource
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
    Measure.quasiMeasurePreserving_snd.ae gaussian_field_ae,
    Measure.quasiMeasurePreserving_snd.ae harmonicDistribution_ae] with ω hx hy he c
  have hs := hy.2.2.1.summable
  change harmonicDistribution ω.2 = Readout.field id harmonicImage ω.2 at he
  rw [whole,freeHarmonic,he,show Readout.field id harmonicImage ω.2 = _ from Raw.harmonic_eq hs]
  exact coordinates_series A _ _ c hx hs

theorem whole_read :
    ∀ᵐ ω ∂freeSource, Raw.read A (whole A ω) = ω.2 := by
  filter_upwards [whole_coordinates A] with ω h
  have he := h 0
  rw [zero_smul,add_zero] at he
  rw [Raw.read,he]

theorem whole_push :
    MeasurePreserving (Raw.read A) (centeredLaw A 1 1).toMeasure Pstd := by
  refine ⟨Raw.measurable_read A,?_⟩
  have he : MeasurePreserving (whole A) freeSource (centeredLaw A 1 1).toMeasure :=
    sum_centeredLaw A
  rw [← he.map_eq,Measure.map_map (Raw.measurable_read A) he.measurable,
    Measure.map_congr (show Raw.read A ∘ whole A =ᵐ[freeSource] Prod.snd from whole_read A)]
  exact (show MeasurePreserving (@Prod.snd Ω Ω) freeSource Pstd from measurePreserving_snd).map_eq

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitRecovery -/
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
local instance bCountPalmVisitRecovery : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitRecovery : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitRecovery : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitRecovery : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change

variable (A : SmoothBasis)

def criticalRead (h : H0) := criticalCircle (Raw.read A h)

theorem criticalRead_meas : Measurable (criticalRead A) :=
  circle_spec.1.comp (Raw.measurable_read A)

theorem criticalRead_path :
    ∀ᵐ ω ∂freeSource, ∀ c : ℝ,
      criticalRead A (whole A ω + c • oneImage) = criticalCircle ω.2 := by
  filter_upwards [whole_coordinates A] with ω hx c
  simp only [criticalRead,Raw.read,hx]

theorem criticalRead_good :
    ∀ᵐ h ∂(centeredLaw A 1 1).toMeasure, NoAtoms (criticalRead A h).toMeasure ∧
      (criticalRead A h).toMeasure.IsOpenPosMeasure :=
  (whole_push A).quasiMeasurePreserving.ae circle_spec.2.1

theorem criticalRead_limit {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)
    (ht : Tendsto a atTop (𝓝 2)) :
    CriticalLength.InProbability (centeredLaw A 1 1).toMeasure
      (fun i => scaledChaos (ha i) (hb i) ∘ Raw.read A) (criticalRead A) := by
  intro u hu
  obtain ⟨v,hv,hl⟩ := circle_spec.2.2 ha hb ht u hu
  exact ⟨v,hv,(whole_push A).quasiMeasurePreserving.ae hl⟩

theorem criticalRead_independent :
    IndepFun (freeBulk A) (criticalRead A ∘ whole A) freeSource := by
  have hi : IndepFun (freeBulk A) (criticalCircle ∘ Prod.snd) freeSource :=
    indepFun_prod (Readout.measurable_field id (bulk A.e)) circle_spec.1
  refine hi.congr EventuallyEq.rfl ?_
  filter_upwards [whole_read A] with ω hx
  exact congrArg criticalCircle hx.symm

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitDecoder -/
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
local instance bCountPalmVisitDecoder : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitDecoder : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitDecoder : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitDecoder : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change

variable (A : SmoothBasis)

def criticalJ := decoder A 2 2 criticalRim
theorem criticalJ_meas : Measurable (criticalJ A) := decoder_meas A 2 2 rim_spec.1
theorem criticalJ_shift : ShiftLaw 2 2 (criticalJ A) := decoder_shift A two_pos 2 criticalRim

theorem criticalJ_circle :
    ∀ᵐ y ∂SequenceLaw.source 1, ∀ c : ℝ,
      length (criticalJ A (common 2 c y)) =
        (multiplier 2 c : ℝ≥0∞) • (criticalCircle y : Measure B) := by
  filter_upwards [decoder_common A two_pos 2 criticalRim] with y hy c
  rw [criticalJ,hy,length_dilate,criticalRim,Function.comp_apply,convertLength,pack_length]

theorem criticalJ_good :
    ∀ᵐ y ∂SequenceLaw.source 1, finite (criticalJ A (common 2 0 y)) ≠ 0 ∧
      NoAtoms (finite (criticalJ A (common 2 0 y))).toMeasure :=
  critical_good A rim_spec.2.1

variable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)

theorem criticalJ_limit (ht : Tendsto a atTop (𝓝 2)) :
    CriticalLength.InProbability (SequenceLaw.source 1)
      (fun i y => dilate (criticalScale (a i))
        (radialJ (ha i) (hb i) (common (boundaryCharge (a i)) 0 y)))
      (fun y => criticalJ A (common 2 0 y)) :=
  nearLength_limit A ha hb (rim_spec.2.2 ha hb ht)

theorem visit_endpoint (ht : Tendsto a atTop (𝓝 2))
    {μ : ProbabilityMeasure Chart}
    (hc : Tendsto (fun i => combined A localCode (nearChart (ha i) (hb i))) atTop (𝓝 μ)) :
    ∃ (ν : ProbabilityMeasure Chart) (c : ℝ), 0 < c ∧
      μ = combined A localCode ν ∧ (∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1) ∧
      Tendsto (fun i => nearChart (ha i) (hb i)) atTop (𝓝 ν) ∧
      Tendsto (fun i => diskConstant (ha i) (hb i) * (criticalScale (a i) : ℝ) ^
        (2 * boundaryCharge (a i) / a i)) atTop (𝓝 c) ∧
      DiskConclusions target 2 c ν (criticalJ A) ∧
      TranslationTail.Formula (modesLaw 2 ν).toMeasure (MobiusChart.second target) 2 2 (-1) :=
  endpoint_of_limits ha hb ht A rim_spec.1 rim_spec.2.1 (rim_spec.2.2 ha hb ht) hc

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitTiny -/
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
local instance bCountPalmVisitTiny : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitTiny : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitTiny : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitTiny : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem tiny_gap {δ r : ℝ} (hp : 0 < δ) (hq : δ ≤ 1/64) {d y v s t : ℝ} (hd : 0 ≤ d) (hd' : d ≤ δ) (hr : r ≤ y)
    (hy : 0 ≤ y) (hv : 0 ≤ v) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hst : s ≤ t + 10*d) :
    exp (d/2*y - (d/2)^2*v/2)*s ≤ exp (-d/2*y - (-d/2)^2*v/2)*t +
      ((2/δ+10)*d)*exp ((δ-1/64)*r + y/64) := by
  let a := d/2*y - (d/2)^2*v/2
  have he : -d/2*y - (-d/2)^2*v/2 = -d*y+a := by unfold a; ring
  have h₁ : s ≤ exp (-d*y) * t + d*(y+10) := by
    have hl := mul_le_mul_of_nonneg_right (add_one_le_exp (-d*y)) hs
    have hh := mul_le_mul_of_nonneg_left hst (exp_pos (-d*y)).le
    have hb := mul_le_mul_of_nonneg_right
      (exp_le_one_iff.mpr (show -d*y ≤ 0 by nlinarith)) hd
    linarith [mul_le_mul_of_nonneg_left hs' (mul_nonneg hd hy)]
  have h₂ : exp a * (y+10) ≤ (2/δ+10) * exp ((δ-1/64)*r + y/64) := by
    have hh : a ≤ δ*y/2 := by
      unfold a
      linarith [mul_nonneg (sq_nonneg (d/2)) hv,mul_le_mul_of_nonneg_right hd' hy]
    have hb : y+10 ≤ (2/δ+10) * exp (δ*y/2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
      have he : (2/δ)*(δ*y/2) = y := by field_simp
      nlinarith [show 0 < 2/δ by positivity]
    calc
      _ ≤ exp (δ*y/2) * ((2/δ+10) * exp (δ*y/2)) := by gcongr
      _ ≤ _ := by
        rw [mul_left_comm,← exp_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply exp_le_exp.mpr
        nlinarith
  rw [he,exp_add]
  change exp a * s ≤ _
  linarith [mul_le_mul_of_nonneg_left h₁ (exp_pos a).le,mul_le_mul_of_nonneg_left h₂ hd]
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitBalance -/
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
local instance bCountPalmVisitBalance : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitBalance : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitBalance : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitBalance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

variable {δ : ℝ} (hp : 0 < δ) (hq : δ ≤ 1/64)
include hp hq

theorem tiny_compare (u : B) (m n : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ δ) (y : Ω) :
    HalfPlane.tilt (d/2) (2*n) (y n) * paid m n (perturb u n (-d) y) ≤
    HalfPlane.tilt (-d/2) (2*n) (y n) * paid m n (perturb u n d y) +
      ENNReal.ofReal ((2/δ+10)*d*exp ((δ-1/64)*m)) * wallCost m n y := by
  by_cases h : 0 < loss m n (perturb u n (-d) y)
  · have hw := loss_wall u (show |-d| ≤ 1 by rw [abs_neg,abs_of_nonneg hd]; linarith) h
    have hy : 0 ≤ y n := by
      have he := hw.1
      unfold fence at he
      linarith [slack_nonneg n,Nat.cast_nonneg (α := ℝ) m]
    have hl : loss m n (perturb u n (-d) y) ≤ 1 :=
      (sub_le_self _ (alive_pos _ _ _)).trans (alive_le _ _ _)
    unfold HalfPlane.tilt paid wallCost
    rw [indicator_of_mem hw,← ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (by positivity),mul_assoc ((2/δ+10)*d),← exp_add,
      ← ENNReal.ofReal_add (mul_nonneg (exp_pos _).le (loss_pos _ _ _)) (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (tiny_gap hp hq hd hd' (r := m) (by have he := hw.1;unfold fence at he;linarith [slack_nonneg n]) hy (by positivity) h.le hl (perturb_loss u m n hd y))
  · rw [paid,ENNReal.ofReal_of_nonpos (le_of_not_gt h),mul_zero]
    exact zero_le _

theorem tiny_loss (u : B) (m n : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ δ) :
    (∫⁻ x, paid m n (drift d (readAt u x)) ∂Pstd) ≤
    (∫⁻ x, paid m n (drift (-d) (readAt u x)) ∂Pstd) +
      ENNReal.ofReal ((2/δ+10)*d*exp ((δ-1/64)*m)) * expense u m n := by
  rw [drift_obs, drift_obs u m n (-d),neg_neg,expense,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h₀ : Measurable (fun y : Ω => exp (y n / 64)) := by fun_prop
  have h : Measurable (fun x => ENNReal.ofReal ((2/δ+10)*d*exp ((δ-1/64)*m)) * wallCost m n (readAt u x)) :=
    measurable_const.mul ((h₀.ennreal_ofReal.indicator
      (wall_meas m n)).comp (readAt_meas u))
  rw [← lintegral_add_right _ h]
  exact lintegral_mono (fun x => tiny_compare hp hq u m n hd hd' _)

theorem tiny_residue (u : B) (m : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ δ)
    (n : ℕ) :
    residue u m (-d) n ≤ residue u m d n +
      ENNReal.ofReal ((2/δ+10)*d*exp ((δ-1/64)*m)) * ∑ i ∈ Finset.range n, expense u m i := by
  induction n with
  | zero => simp [residue,alive]
  | succ n ih =>
    let A := ∫⁻ x, paid m n (drift (-d) (readAt u x)) ∂Pstd
    have ha : A ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((le_add_left (le_refl A)).trans ((residue_split u m (-d) n).symm.le.trans (residue_le _ _ _ _)))
    rw [residue_split u m (-d) n,residue_split u m d n] at ih
    rw [Finset.sum_range_succ,mul_add]
    apply (ENNReal.add_le_add_iff_left ha).mp
    rw [add_comm A]
    refine ih.trans ?_
    refine le_trans (add_le_add (add_le_add le_rfl (tiny_loss hp hq u m n hd hd')) le_rfl) ?_
    dsimp [A]
    exact le_of_eq (by simp only [add_assoc,add_comm,add_left_comm])
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitGrowth -/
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
local instance bCountPalmVisitGrowth : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitGrowth : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitGrowth : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitGrowth : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]


def smallFactor (δ : ℝ) (m : ℕ) := exp ((m:ℝ)/64+δ*m)

def smallConst (δ : ℝ) :=
  exp ((4*log 2 + 10)/64) * ((constantRate 10 + 12/δ)^3 + 7 * exp 13)

theorem small_charge {δ : ℝ} (hp : 0 < δ) (m : ℕ) :
    chargeConst m ≤ smallFactor δ m * smallConst δ := by
  have he : constantRate (m+10) ≤ exp (δ*m/3)*(constantRate 10+12/δ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _)
      (by unfold constantRate;positivity))
    have hh : δ*m/3 * (12/δ) = 4*m := by field_simp;ring
    have h := mul_nonneg (show 0 ≤ δ*m/3 by positivity)
      (show 0 ≤ constantRate 10 by unfold constantRate;positivity)
    unfold constantRate at *
    push_cast at *
    linarith [show 0 < 12/δ by positivity]
  have hf := pow_le_pow_left₀ (by unfold constantRate;positivity) he 3
  rw [mul_pow,← exp_nat_mul,show (↑(3:ℕ):ℝ)*(δ*m/3) = δ*m by push_cast;ring] at hf
  unfold chargeConst smallFactor smallConst
  rw [show (m:ℝ)/64+δ*m = δ*m + m/64 by ring,exp_add,mul_comm (exp (δ*m)),mul_assoc,mul_left_comm (exp (δ*m)),
    ← mul_assoc (exp ((m:ℝ)/64)),← exp_add,
    show (m:ℝ)/64 + (4*log 2 + 10)/64 = (4*log 2 + m + 10)/64 by ring]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [mul_add]
  exact add_le_add hf (le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr (by positivity)))

variable {δ : ℝ} (hp : 0 < δ)
include hp

theorem small_early_charge (u : B) (m n : ℕ) :
    (expense u m n).toReal ≤ smallFactor δ m * (price 0 n * (1 + exp (-slack n) * exp 13)) := by
  have hh := (charge_bound u m n).trans
    (mul_le_mul_of_nonneg_left (add_le_add prob_le_one le_rfl) (zero_le _))
  have he := ENNReal.toReal_mono (by finiteness) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_one,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_ofReal (show 0 ≤ price m n by unfold price;positivity)] at he
  refine he.trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold price smallFactor
  rw [← exp_add]
  apply exp_le_exp.mpr
  push_cast
  linarith [show 0 ≤ δ*m by positivity]

theorem small_price_envelope : ∃ f : ℕ → ℝ, Summable f ∧
    ∀ m n u, (expense u m n).toReal ≤ smallFactor δ m * f n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp decay_all
  let f := fun n => if n < N then price 0 n * (1 + exp (-slack n)*exp 13)
      else smallConst δ * (n:ℝ)^(-19/16:ℝ)
  have hg : Summable (fun n : ℕ => smallConst δ * (n:ℝ)^(-19/16:ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-19/16:ℝ) < -1)).mul_left _
  have hs : Summable f := hg.congr_atTop (by
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [f,not_lt.mpr hn])
  refine ⟨f,hs,fun m n u => ?_⟩
  by_cases hn : n < N
  · unfold f
    rw [if_pos hn]
    exact small_early_charge hp _ _ _
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN n (le_of_not_gt hn) m u)
  have hpos : 0 ≤ chargeConst m := by unfold chargeConst constantRate; positivity
  rw [ENNReal.toReal_ofReal (by positivity)] at he
  unfold f
  rw [if_neg hn,← mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_right (small_charge hp _) (by positivity))
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitSurvival -/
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
local instance bCountPalmVisitSurvival : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitSurvival : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitSurvival : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitSurvival : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

variable {δ : ℝ} (hp : 0 < δ) (hq : δ ≤ 1/64)
include hp hq

theorem tiny_survival :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : B) (m : ℕ) {d : ℝ}, 0 < d → d ≤ δ →
      Pstd (readAt u ⁻¹' survive m d) ≤ ENNReal.ofReal (d*C*exp (2*δ*m)) := by
  obtain ⟨f,hf,h⟩ := small_price_envelope hp
  let C := |∑' n, f n| + 1
  have hC : 0 < C := by unfold C;positivity
  refine ⟨1+(2/δ+10)*C,by positivity,fun u m d hd hh => ?_⟩
  obtain ⟨n,hn⟩ := drift_spent u m hd
  have he : Pstd (readAt u ⁻¹' survive m d) ≤ residue u m (-d) (n+1) := by
    rw [← lintegral_indicator_one (readAt_meas u (survive_meas m d))]
    apply lintegral_mono
    intro x
    by_cases h : x ∈ readAt u ⁻¹' survive m d
    · have ht (i : ℕ) (_ : i < n+1) : drift (-d) (readAt u x) i ≤ fence m i := by
        unfold drift
        linarith [show readAt u x i ≤ fence m i + d*i from h i]
      dsimp only
      rw [alive_full ht,ENNReal.ofReal_one,indicator_of_mem h]
      exact le_rfl
    rw [indicator_of_notMem h]
    exact zero_le _
  have hc : ∑ i ∈ Finset.range (n+1), expense u m i ≤ ENNReal.ofReal (smallFactor δ m * C) := by
    rw [← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr fun i _ => expense_finite _ _ _),
      ENNReal.toReal_sum (fun _ _ => expense_finite _ _ _)]
    apply ENNReal.ofReal_le_ofReal
    have hs : 0 < smallFactor δ m := exp_pos _
    refine (Finset.sum_le_sum (fun i _ => h m i u)).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hs.le
    have hf' (i) : 0 ≤ f i := nonneg_of_mul_nonneg_right
      (ENNReal.toReal_nonneg.trans (h m i u)) hs
    exact (hf.sum_le_tsum _ (fun i _ => hf' i)).trans ((le_abs_self _).trans (by unfold C;linarith))
  refine (he.trans (tiny_residue hp hq u m hd.le hh _)).trans
    ((add_le_add hn (mul_le_mul_of_nonneg_left hc (zero_le _))).trans ?_)
  unfold smallFactor
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add hd.le (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (2/δ+10)*d*exp ((δ-1/64)*m)*(exp ((m:ℝ)/64+δ*m)*C) =
      d*((2/δ+10)*C)*exp (2*δ*m) by
    rw [← mul_assoc, mul_assoc ((2/δ+10)*d),← exp_add]
    ring_nf]
  nlinarith [mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr (by positivity : 0 ≤ 2*δ*m)) hd.le]
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitLow -/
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
local instance bCountPalmVisitLow : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitLow : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitLow : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitLow : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]


def rise (b : ℝ) (j : ℕ) : ℕ := ⌈b*(2*j+10)⌉₊
def lowGrid (m : ℕ) (d b : ℝ) (j : ℕ) : Set Ω :=
  survive m d ∩ {y | y j ≤ -2*b*j}

theorem lowGrid_meas (m : ℕ) (d b : ℝ) (j : ℕ) : MeasurableSet (lowGrid m d b j) :=
  (survive_meas m d).inter (measurableSet_le (measurable_pi_apply j) measurable_const)

theorem low_shift (u : B) (m : ℕ) (d : ℝ) {b : ℝ} (hb : 0 < b) (j : ℕ) :
    Pstd (readAt u ⁻¹' lowGrid m d b j) ≤
      ENNReal.ofReal (exp (-b^2*j)) * Pstd (readAt u ⁻¹' survive (m+rise b j) d) := by
  let F := (survive m d).indicator (1 : Ω → ℝ≥0∞)
  have hm : Measurable F := measurable_one.indicator (survive_meas _ _)
  have he := tilt_test (nearProbe u) (nearProbe_lt u) (nearProbe_lt u j) (-2*b) hm
  rw [← lintegral_indicator_one (readAt_meas u (lowGrid_meas m d b j)),
    ← lintegral_indicator_one (readAt_meas u (survive_meas _ _))]
  refine le_trans (b := ENNReal.ofReal (exp (-b^2*j)) * ∫⁻ x,
    bias (-2*b) (nearProbe u j) x * F (readAt u x) ∂Pstd) ?_ ?_
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    dsimp only
    by_cases hx : readAt u x ∈ lowGrid m d b j
    · unfold F
      rw [indicator_of_mem (mem_preimage.mpr hx),indicator_of_mem hx.1,Pi.one_apply,Pi.one_apply,
        mul_one,bias,near_diag,HalfPlane.tilt,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
        ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      apply one_le_exp_iff.mpr
      have hh := mul_le_mul_of_nonneg_left hx.2 hb.le
      unfold readAt at hh
      nlinarith
    rw [indicator_of_notMem (mt mem_preimage.mp hx)]
    exact zero_le _
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  unfold readAt
  rw [he]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases hx : (fun i => obs (nearProbe u i) x + -2*b/2 * K (nearProbe u i) (nearProbe u j)) ∈ survive m d
  · have hz : readAt u x ∈ survive (m+rise b j) d := by
      intro i
      have hk : K (nearProbe u i) (nearProbe u j) ≤ 2*j+10 := by
        rcases le_total i j with hij|hij
        · linarith [(abs_le.mp (pair_grid u hij)).2,show (i:ℝ) ≤ j by exact_mod_cast hij]
        rw [kernel_symm]
        linarith [(abs_le.mp (pair_grid u hij)).2]
      have h := hx i
      unfold fence at *
      unfold readAt
      dsimp only at h
      push_cast
      have hc : b*(2*j+10) ≤ (rise b j : ℝ) := Nat.le_ceil _
      linarith [mul_le_mul_of_nonneg_left hk hb.le]
    unfold F
    unfold readAt at hz
    rw [indicator_of_mem hx,indicator_of_mem (mem_preimage.mpr hz)]
    exact le_rfl
  unfold F
  rw [indicator_of_notMem hx]
  exact zero_le _


theorem low_rate (m : ℕ) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : B) (j : ℕ) {d : ℝ}, 0 < d → d ≤ b/64 →
      Pstd (readAt u ⁻¹' lowGrid m d b j) ≤ ENNReal.ofReal (d*(C*exp (-(b^2/2)*j))) := by
  obtain ⟨C,hC,h⟩ := tiny_survival (by positivity : 0 < b/64) (by linarith)
  refine ⟨C*exp (2*(b/64)*(m+10*b+1)),by positivity,fun u j d hd hd' => ?_⟩
  refine (low_shift u m d hb j).trans
    ((mul_le_mul_of_nonneg_left (h u _ hd hd') (zero_le _)).trans ?_)
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm,← exp_add,mul_assoc d C,mul_assoc C,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  push_cast
  have he : (rise b j : ℝ) < b*(2*j+10)+1 := Nat.ceil_lt_add_one (by positivity)
  linarith [mul_lt_mul_of_pos_left he hb,show 0 ≤ b^2*j by positivity]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitMiss -/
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
local instance bCountPalmVisitMiss : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitMiss : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitMiss : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitMiss : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]


def missed (c : ℝ) (j : ℕ) (x : Ω) := (⋃ i, high c x j i)ᶜ

theorem missed_open (c : ℝ) (j : ℕ) (x : Ω) : IsOpen (missed c j x) := by
  rw [missed,isOpen_compl_iff]
  apply isClosed_iUnion_of_finite
  intro i
  unfold high
  split
  · exact isClosed_closedBall
  exact isClosed_empty

theorem missed_joint (c : ℝ) (j : ℕ) : MeasurableSet {p : Ω × B | p.2 ∈ missed c j p.1} := by
  change MeasurableSet {p : Ω × B | p.2 ∈ ⋃ i, high c p.1 j i}ᶜ
  apply MeasurableSet.compl
  simp only [mem_iUnion,setOf_exists]
  apply MeasurableSet.iUnion
  intro i
  have h : Measurable (fun p : Ω × B => pathAt (gridPt j i) p.1 j) :=
    (obs_meas _).comp measurable_fst
  convert (measurableSet_lt (measurable_const (a := 2*c*j)) h).inter
    (measurable_snd (isClosed_closedBall (x := gridPt j i) (ε := 2*exp (-(j:ℝ)))).measurableSet) using 1
  ext p
  simp only [mem_setOf_eq,high,mem_inter_iff,mem_preimage]
  split <;> simp_all

def missedMass (c : ℝ) (j : ℕ) (M : Ω → FiniteMeasure B) (x : Ω) :=
  (M x : Measure B) (missed c j x)

theorem missed_meas (c : ℝ) (j : ℕ) {M : Ω → FiniteMeasure B} (hm : Measurable M) :
    Measurable (missedMass c j M) := by
  have h := root_int_meas hm
    ((show Measurable (1 : Ω × B → ℝ≥0∞) from measurable_one).indicator (missed_joint c j))
  have he (x : Ω) : missedMass c j M x = ∫⁻ z, {p : Ω × B | p.2 ∈ missed c j p.1}.indicator
      (1 : Ω × B → ℝ≥0∞) (x,z) ∂(M x : Measure B) :=
    (lintegral_indicator_one (missed_open c j x).measurableSet).symm
  exact (funext he).symm ▸ h

theorem missed_liminf (c : ℝ) (j : ℕ) {M : Ω → FiniteMeasure B} {N : ℕ → Ω → FiniteMeasure B}
    {x : Ω} (h : Tendsto (fun i => N i x) atTop (𝓝 (M x))) :
    missedMass c j M x ≤ liminf (fun i => missedMass c j (N i) x) atTop := by
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  exact le_liminf_of_le (by isBoundedDefault) ((open_eventual h (missed_open c j x) hr).mono fun _ hh => hh.le)


def failsGrid (m : ℕ) (d b : ℝ) (j : ℕ) :=
  {p : B × Ω | readNet p ∈ lowGrid m d b j}

theorem fails_meas (m : ℕ) (d b : ℝ) (j : ℕ) : MeasurableSet (failsGrid m d b j) :=
  (measurable_pi_lambda _ readNet_meas) (lowGrid_meas _ _ _ _)

theorem fails_seen (m : ℕ) (d b : ℝ) (j : ℕ) (x : Ω) (z : B) :
    netProbes.seen (x,z) ∈ failsGrid m d b j ↔ readAt z x ∈ lowGrid m d b j := by
  have he : readNet (netProbes.seen (x,z)) = readAt z x := by
    funext k
    simp only [readNet,Probes.seen,netProbes,Nat.unpair_pair]
    rfl
  exact (congrArg (· ∈ lowGrid m d b j) he).to_iff

theorem fails_clear {a b c : ℝ} (ha : 0 < a) (hb : a < 2)
    (h : 2*c+4*b ≤ a) {m j : ℕ} (hj : 2 ≤ b*j)
    {x : Ω} (hx : x ∈ goodGrid m) {z : B} (hz : z ∈ missed c j x) :
    netProbes.cleared a 1 (x,z) ∈ failsGrid m (2-a) b j := by
  refine ⟨goodRoot_clear ha hb hx z,?_⟩
  let i : Fin (gridSize j) := ⟨gridIndex j z,grid_lt j z⟩
  have hh : pathAt (gridPt j i) x j ≤ 2*c*j := by
    by_contra! ht
    apply hz
    refine mem_iUnion.mpr ⟨i,?_⟩
    rw [high,if_pos ht,mem_closedBall,dist_comm,Subtype.dist_eq,dist_eq_norm]
    exact grid_near j z
  change readNet (netProbes.cleared a 1 (x,z)) j ≤ -2*b*j
  simp only [readNet,Probes.cleared,netProbes,Nat.unpair_pair]
  change obs (pt j (gridPt j (gridIndex j z))) x ≤ 2*c*j at hh
  linarith [mul_le_mul_of_nonneg_left (grid_lower j z) ha.le,
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) j)]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitBadMass -/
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
local instance bCountPalmVisitBadMass : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitBadMass : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitBadMass : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitBadMass : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change

theorem miss_bound {a b c : ℝ} (ha : 0 < a) (hb : a < 2)
    (h : 2*c+4*b ≤ a) {m j : ℕ} (hj : 2 ≤ b*j)
    {T : ℝ≥0∞} (ht : ∀ u, Pstd (readAt u ⁻¹' lowGrid m (2-a) b j) ≤ T) :
    (∫⁻ x in goodGrid m, missedMass c j (sub_limit ha hb) x ∂Pstd) ≤ T := by
  let F := (failsGrid m (2-a) b j).indicator (1 : B × Ω → ℝ≥0∞)
  have hh : (∫⁻ z, ∫⁻ x, F (netProbes.seen (x,z)) ∂Pstd ∂mCircle) ≤ T := by
    refine le_trans (b := ∫⁻ _ : B, T ∂mCircle) (lintegral_mono ?_) (by simp)
    intro z
    refine le_trans ?_ (ht z)
    rw [← lintegral_indicator_one (readAt_meas z (lowGrid_meas _ _ _ _))]
    apply lintegral_mono
    intro x
    dsimp only
    by_cases hx : readAt z x ∈ lowGrid m (2-a) b j
    · unfold F
      rw [indicator_of_mem ((fails_seen _ _ _ _ _ _).mpr hx),indicator_of_mem (mem_preimage.mpr hx)]
      exact le_rfl
    unfold F
    rw [indicator_of_notMem (mt (fails_seen _ _ _ _ _ _).mp hx)]
    exact zero_le _
  have hm : Measurable F := measurable_one.indicator (fails_meas _ _ _ _)
  rw [← netProbes.rooted_integral ha hb hm] at hh
  rw [← lintegral_indicator (goodGrid_meas m)]
  refine (lintegral_mono ?_).trans hh
  intro x
  by_cases hx : x ∈ goodGrid m
  · rw [indicator_of_mem hx,missedMass,← lintegral_indicator_one (missed_open c j x).measurableSet]
    apply lintegral_mono
    intro z
    dsimp only
    by_cases hz : z ∈ missed c j x
    · unfold F
      rw [indicator_of_mem hz,indicator_of_mem (fails_clear ha hb h hj hx hz)]
      exact le_rfl
    rw [indicator_of_notMem hz]
    exact zero_le _
  rw [indicator_of_notMem hx]
  exact zero_le _

theorem miss_scaled {a b c : ℝ} (ha : 0 < a) (hb : a < 2)
    (h : 2*c+4*b ≤ a) {m j : ℕ} (hj : 2 ≤ b*j)
    {T : ℝ} (hT : 0 ≤ T) (ht : ∀ u, Pstd (readAt u ⁻¹' lowGrid m (2-a) b j) ≤
      ENNReal.ofReal ((2-a)*T)) :
    (∫⁻ x in goodGrid m, missedMass c j (scaledChaos ha hb) x ∂Pstd) ≤ ENNReal.ofReal T := by
  change (∫⁻ x in goodGrid m, (criticalScale a:ℝ≥0∞) *
    missedMass c j (sub_limit ha hb) x ∂Pstd) ≤ _
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine (mul_le_mul_of_nonneg_left (miss_bound ha hb h hj ht) (zero_le _)).trans ?_
  have hp := sub_pos.mpr hb
  rw [show (criticalScale a:ℝ≥0∞) = ENNReal.ofReal (1/(2*(2-a))) by rfl,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitPort -/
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
local instance bCountPalmVisitPort : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitPort : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitPort : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitPort : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change

theorem miss_critical (m : ℕ) {b c : ℝ} (hp : 0 < b) (hp' : b ≤ 1) (hc : 2*c+4*b < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 2 ≤ b*j →
      (∫⁻ x in goodGrid m, missedMass c j criticalCircle x ∂Pstd) ≤
      ENNReal.ofReal (C*exp (-(b^2/2)*j)) := by
  obtain ⟨C,hC,h⟩ := low_rate m hp hp'
  obtain ⟨v,hv,hl⟩ := circle_spec.2.2 approach_pos approach_lt approach_limit id strictMono_id
  refine ⟨C,hC,fun j hj => ?_⟩
  let U := fun i => scaledChaos (approach_pos (v i)) (approach_lt (v i))
  let f := fun i => missedMass c j (U i)
  have hf (i) : Measurable (f i) := missed_meas c j (scaled_meas _ _)
  refine le_trans (b := ∫⁻ x in goodGrid m, liminf (fun i => f i x) atTop ∂Pstd) ?_
    ((lintegral_liminf_le hf).trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hl] with x hx
    exact missed_liminf c j (N := U) hx
  have he := approach_limit.comp hv.tendsto_atTop
  refine liminf_le_of_le (h := ?_)
  intro r hr
  obtain ⟨i,hi,hi',hi''⟩ := (hr.and ((he.eventually (le_mem_nhds hc)).and
    (he.eventually (le_mem_nhds (by linarith : 2-b/64 < 2))))).exists
  have hs : 2 - approach (v i) ≤ b/64 := by change 2-b/64 ≤ approach (v i) at hi'';linarith
  exact hi.trans (miss_scaled (approach_pos _) (approach_lt _) hi' hj (by positivity)
    (fun u => h u j (sub_pos.mpr (approach_lt _)) hs))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
