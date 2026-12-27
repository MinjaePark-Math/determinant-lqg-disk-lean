import DiskDet.PalmTrioDecay
import DiskDet.CircleProcessLaw

/-! ## PalmTrioObserve -/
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
local instance bCountPalmTrioObserve : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioObserve : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioObserve : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioObserve : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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
open TwoCharge SequenceLaw
variable (A : SmoothBasis) {a : ℕ → ℝ} (hp : ∀ i, 0 < a i) (hs : ∀ i, a i < 2)
  (ht : Tendsto a atTop (𝓝 2))

def endSlice (c : ℝ) := orderedLocal target (sliceLaw 2 c (criticalJ_meas A))

include ht in
theorem ordered_passage (c : ℝ) :
    Tendsto (fun i => nearSlice (hp i) (hs i) c) atTop (𝓝 (endSlice A c)) := by
  apply orderedLocal_limit _ target (slice_good two_pos (criticalJ_meas A)
    (criticalJ_shift A) (criticalJ_good A) c)
  apply slice_from_length (fun i => charge_positive (hp i)) two_pos (charge_limit ht)
  exact shifted_in_probability (speed_limit ht)
    (fun i => scaled_shift (radialJ_shift (hp i) (hs i)) (criticalScale (a i))) (criticalJ_shift A)
    (criticalJ_limit A hp hs ht) c

def sliceValue (f : State →ᵇ ℝ≥0) (b c : ℝ) (ρ : ProbabilityMeasure State) :=
  ENNReal.ofReal (exp (-b^2*c)) * ∫⁻ z, (f z : ℝ≥0∞) ∂ρ.toMeasure

theorem sliceValue_meas (f : State →ᵇ ℝ≥0) (b : ℝ) {J : H0 → Perimeter} (hJ : Measurable J) :
    Measurable (fun c => sliceValue f b c (orderedLocal target (sliceLaw b c hJ))) := by
  apply Measurable.mul (by fun_prop)
  exact f.continuous.measurable.coe_nnreal_ennreal.lintegral_kernel
    (κ := sliceKernel target b hJ)

theorem sliceValue_integral (f : State →ᵇ ℝ≥0) (b : ℝ) {J : H0 → Perimeter} (hJ : Measurable J) :
    (∫⁻ z, (f z : ℝ≥0∞) ∂leftLaw target b hJ) =
      ∫⁻ c, sliceValue f b c (orderedLocal target (sliceLaw b c hJ)) := by
  have hm := f.continuous.measurable.coe_nnreal_ennreal
  have hv : Measurable (fun c => ∫⁻ z, (f z : ℝ≥0∞) ∂(orderedLocal target (sliceLaw b c hJ)).toMeasure) :=
    hm.lintegral_kernel (κ := sliceKernel target b hJ)
  rw [left_integral target b hJ hm,constantLaw,lintegral_withDensity_eq_lintegral_mul _
    (by fun_prop) hv]
  rfl

include ht in
theorem sliceValue_passage (f : State →ᵇ ℝ≥0) (c : ℝ) :
    Tendsto (fun i => sliceValue f (boundaryCharge (a i)) c (nearSlice (hp i) (hs i) c))
      atTop (𝓝 (sliceValue f 2 c (endSlice A c))) := by
  have hd := ENNReal.tendsto_ofReal ((((charge_limit ht).pow 2).neg.mul_const c).rexp)
  exact ENNReal.Tendsto.mul hd (Or.inl (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')
    (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp (ordered_passage A hp hs ht c) f)
    (Or.inr ENNReal.ofReal_ne_top)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioEnvelope -/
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
local instance bCountPalmTrioEnvelope : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioEnvelope : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioEnvelope : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioEnvelope : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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
open TwoCharge SequenceLaw
variable (A : SmoothBasis) {a : ℕ → ℝ} (hp : ∀ i, 0 < a i) (hs : ∀ i, a i < 2)
  (ht : Tendsto a atTop (𝓝 2))

theorem test_slab (n : ℕ) (f : State →ᵇ ℝ≥0) (hf : ∀ z ∉ slab n, f z = 0)
    (ρ : ProbabilityMeasure State) :
    (∫⁻ z, (f z : ℝ≥0∞) ∂ρ.toMeasure) ≤ ENNReal.ofReal (dist f 0) * ρ.toMeasure (slab n) := by
  rw [← setLIntegral_const,← lintegral_indicator (slab_meas n)]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ slab n
  · rw [indicator_of_mem hz]
    have he : (f z : ℝ) ≤ (dist f 0) := by
      have h : dist (f z) 0 ≤ dist f 0 := BoundedContinuousFunction.dist_coe_le_dist (g := 0) z
      simpa [NNReal.dist_eq] using h
    simpa using ENNReal.ofReal_le_ofReal he
  · simp [hf z hz]

theorem slab_envelope (n : ℕ) (f : State →ᵇ ℝ≥0) (hf : ∀ z ∉ slab n, f z = 0) :
    ∃ g : ℝ → ℝ≥0∞, (∫⁻ c, g c) ≠ ∞ ∧
      ∀ {a : ℝ} (ha : 0 < a) (hb : a < 2), 2-a ≤ 1/128 →
      ∀ c : ℝ, sliceValue f (boundaryCharge a) c (nearSlice ha hb c) ≤ g c := by
  obtain ⟨C,hC,hu⟩ := slab_decay n
  refine ⟨fun c => ENNReal.ofReal ((dist f 0) * (C * falling c)),?_,?_⟩
  · have hi := (falling_integrable.const_mul C).const_mul (dist f 0)
    exact (lintegral_ofReal_ne_top_iff_integrable hi.1
      (ae_of_all _ fun c => mul_nonneg dist_nonneg (mul_nonneg hC.le (exp_pos _).le))).mpr hi
  intro a ha hb hd c
  unfold sliceValue
  refine (mul_le_mul_of_nonneg_left (test_slab n f hf _) (zero_le _)).trans ?_
  dsimp only
  rw [mul_left_comm,ENNReal.ofReal_mul (dist_nonneg)]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  have he := ENNReal.ofReal_le_ofReal (hu ha hb hd c)
  rwa [ENNReal.ofReal_mul (exp_pos _).le,ofReal_measureReal] at he

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioPassage -/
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
local instance bCountPalmTrioPassage : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioPassage : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioPassage : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioPassage : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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
open TwoCharge SequenceLaw
variable (A : SmoothBasis) {a : ℕ → ℝ} (hp : ∀ i, 0 < a i) (hs : ∀ i, a i < 2)
  (ht : Tendsto a atTop (𝓝 2))

include ht in
theorem slab_passage (n : ℕ) (f : State →ᵇ ℝ≥0) (hf : ∀ z ∉ slab n, f z = 0) :
    (∫⁻ z, (f z : ℝ≥0∞) ∂endLaw A) ≠ ∞ ∧
      Tendsto (fun i => ∫⁻ z, (f z : ℝ≥0∞) ∂nearLaw (hp i) (hs i)) atTop
        (𝓝 (∫⁻ z, (f z : ℝ≥0∞) ∂endLaw A)) := by
  obtain ⟨g,hg,he⟩ := slab_envelope n f hf
  have hh : ∀ᶠ i in atTop, 2 - a i ≤ 1/128 := by
    filter_upwards [ht.eventually (le_mem_nhds (by norm_num : (255:ℝ)/128 < 2))] with i hi
    linarith
  simp only [endLaw,nearLaw,sliceValue_integral]
  constructor
  · refine ne_top_of_le_ne_top hg (lintegral_mono fun c => ?_)
    exact le_of_tendsto (sliceValue_passage A hp hs ht f c)
      (hh.mono fun i hi => he (hp i) (hs i) hi c)
  refine tendsto_lintegral_filter_of_dominated_convergence g ?_ ?_ hg ?_
  · exact Eventually.of_forall fun i => sliceValue_meas f _ (nearJ_meas (hp i) (hs i))
  · exact hh.mono fun i hi => ae_of_all _ (he (hp i) (hs i) hi)
  · exact ae_of_all _ (sliceValue_passage A hp hs ht f)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioCut -/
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
local instance bCountPalmTrioCut : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioCut : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioCut : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioCut : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

def params (z : State) : Parameters := (CriticalLocalization.mass z,z.2)

theorem params_cont : Continuous params := mass_cont.prodMk continuous_snd

def freeCut (n : ℕ) (u : Parameters) : ℝ≥0 :=
  (min 1 (min (radius n - u.1) (radius n * min u.1 (spacing (marks u.2)) - 1))).toNNReal

theorem freeCut_cont (n : ℕ) : Continuous (freeCut n) := by
  have hh := spacing_cont.comp (marks_cont.comp (continuous_snd (X := ℝ)))
  unfold freeCut
  exact continuous_real_toNNReal.comp (continuous_const.min ((continuous_const.sub continuous_fst).min
    ((continuous_const.mul (continuous_fst.min hh)).sub continuous_const)))

theorem freeCut_le (n : ℕ) (u : Parameters) : freeCut n u ≤ 1 := by
  rw [freeCut,Real.toNNReal_le_iff_le_coe]
  exact min_le_left _ _

theorem freeCut_support {n : ℕ} {u : Parameters} (hu : freeCut n u ≠ 0) : u ∈ box n := by
  have h := pos_iff_ne_zero.mpr hu
  simp only [freeCut,Real.toNNReal_pos,lt_min_iff,sub_pos] at h
  have hl : (radius n)⁻¹ ≤ min u.1 (spacing (marks u.2)) := by
    rw [← one_div,div_le_iff₀' (radius_pos n)]
    exact h.2.2.le
  exact ⟨⟨hl.trans (min_le_left _ _),h.2.1.le⟩,hl.trans (min_le_right _ _)⟩

def freeTest (n : ℕ) : State →ᵇ ℝ≥0 :=
  ⟨⟨freeCut n ∘ params,(freeCut_cont n).comp params_cont⟩,1,by
    intro x y
    change dist (freeCut n (params x)) (freeCut n (params y)) ≤ 1
    rw [NNReal.dist_eq,abs_le]
    have hx := NNReal.coe_le_coe.mpr (freeCut_le n (params x))
    have hy := NNReal.coe_le_coe.mpr (freeCut_le n (params y))
    simp only [NNReal.coe_one] at hx hy
    constructor <;> linarith [NNReal.coe_nonneg (freeCut n (params x)),NNReal.coe_nonneg (freeCut n (params y))]⟩

theorem freeTest_supported (n : ℕ) : ∀ z ∉ slab n, freeTest n z = 0 := by
  intro z hz
  by_contra hn
  have h := freeCut_support (u := params z) (n := n) hn
  have he : exp (-(n:ℝ)) ≤ (radius n)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ (radius_pos n) (add_one_le_exp _)
  exact hz ⟨he.trans h.1.1,he.trans h.2⟩

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioParameter -/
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
local instance bCountPalmTrioParameter : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioParameter : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioParameter : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioParameter : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

def freeVolume (n : ℕ) (r : ℝ) :=
  ∫⁻ u, powerWeight r u * (freeCut n u : ℝ≥0∞) ∂markBase

theorem free_identity {a : ℝ} (ha : 0 < a) (hb : a < 2) {f : State → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂nearLaw ha hb) =
      ENNReal.ofReal (scaledConstant ha hb) *
        ∫⁻ u, powerWeight (-(2 + 4/a^2)) u *
          (∫⁻ z, f z ∂(markSlice ha hb u).toMeasure) ∂markBase := by
  have hG : Measurable (fun u => ∫⁻ z, f z ∂family (markSlice_meas ha hb) u) := hf.lintegral_kernel
  rw [near_factor,lintegral_smul_measure,rightLaw,
    Measure.lintegral_bind (family (markSlice_meas ha hb)).aemeasurable hf.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (powerWeight_meas _) hG]
  rfl

theorem parameter_identity {a : ℝ} (ha : 0 < a) (hb : a < 2) (n : ℕ) :
    (∫⁻ z, (freeTest n z : ℝ≥0∞) ∂nearLaw ha hb) =
      ENNReal.ofReal (scaledConstant ha hb) * freeVolume n (-(2 + 4/a^2)) := by
  rw [free_identity ha hb (freeTest n).continuous.measurable.coe_nnreal_ennreal]
  apply congrArg (ENNReal.ofReal (scaledConstant ha hb) * ·)
  apply lintegral_congr_ae
  filter_upwards [base_positive (inverseHaar target)] with u hu
  apply congrArg (_ * ·)
  have he : (∫⁻ _ : State, (freeCut n u : ℝ≥0∞) ∂(markSlice ha hb u).toMeasure) =
      (freeCut n u : ℝ≥0∞) := by simp
  refine Eq.trans ?_ he
  apply lintegral_congr_ae
  filter_upwards [markSlice_fixed ha hb u hu] with z hz
  change (freeCut n (params z) : ℝ≥0∞) = _
  rw [show params z = u from Prod.ext hz.1 hz.2]

theorem end_free_pos (A : SmoothBasis) :
    ∃ n, 0 < ∫⁻ z, (freeTest n z : ℝ≥0∞) ∂endLaw A := by
  obtain ⟨n,hn⟩ := endLaw_window A
  rw [CriticalLocalization.localized,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hn
  refine ⟨n,hn.trans_le (lintegral_mono fun z => ?_)⟩
  change ENNReal.ofReal (chi n z) ≤ (freeCut n (params z) : ℝ≥0∞)
  rw [← ENNReal.ofReal_coe_nnreal,freeCut,Real.coe_toNNReal']
  apply ENNReal.ofReal_le_ofReal
  simp only [chi,upper,lower,params]
  rw [max_comm 0]
  exact max_le_max (min_le_min le_rfl (min_le_min (sub_le_sub le_rfl (le_max_right _ _)) le_rfl)) le_rfl

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioVolume -/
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
local instance bCountPalmTrioVolume : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioVolume : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioVolume : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioVolume : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

theorem volume_bound (n : ℕ) :
    ∃ g : Parameters → ℝ≥0∞, (∫⁻ u, g u ∂markBase) ≠ ∞ ∧
      ∀ {r : ℝ}, r ∈ Icc (-4:ℝ) (-2) →
      ∀ u, powerWeight r u * (freeCut n u : ℝ≥0∞) ≤ g u := by
  obtain ⟨M,hM⟩ := box_power_bound n
  haveI : IsLocallyFiniteMeasure markBase := base_local _
  have hπ := compact_parameter_mass target markBase n
  have hbox : MeasurableSet (box n) := measurableSet_Icc.prod
    (measurableSet_le measurable_const (spacing_cont.comp marks_cont).measurable)
  refine ⟨(box n).indicator (fun _ => ENNReal.ofReal M),?_,?_⟩
  · rw [lintegral_indicator hbox,setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hπ.ne
  intro r hr u
  by_cases h : u ∈ box n
  · rw [indicator_of_mem h]
    refine (mul_le_of_le_one_right (zero_le _) ?_).trans
      (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM u h r hr)))
    exact_mod_cast freeCut_le n u
  · rw [show freeCut n u = 0 from Classical.byContradiction (fun he => h (freeCut_support he))]
    simp

theorem volume_passage (n : ℕ) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 (-3))) :
    freeVolume n (-3) ≠ ∞ ∧ Tendsto (fun i => freeVolume n (r i)) atTop (𝓝 (freeVolume n (-3))) := by
  obtain ⟨g,hg,he⟩ := volume_bound n
  refine ⟨ne_top_of_le_ne_top hg (lintegral_mono (he (by norm_num))),?_⟩
  refine tendsto_lintegral_filter_of_dominated_convergence g ?_ ?_ hg ?_
  · exact Eventually.of_forall fun i =>
      (powerWeight_meas _).mul (freeCut_cont n).measurable.coe_nnreal_ennreal
  · filter_upwards [hr.eventually (Icc_mem_nhds (by norm_num : (-4:ℝ) < -3)
      (by norm_num : (-3:ℝ) < -2))] with i hi
    exact ae_of_all _ (he hi)
  · filter_upwards [base_positive (inverseHaar target)] with u hu
    exact ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (tendsto_const_nhds.rpow hr (Or.inl hu.ne')))
      (Or.inr ENNReal.coe_ne_top) tendsto_const_nhds (Or.inr ENNReal.ofReal_ne_top)

theorem volume_zero {n : ℕ} (hh : freeVolume n (-3) = 0) (r : ℝ) : freeVolume n r = 0 := by
  have he := (lintegral_eq_zero_iff ((powerWeight_meas _).mul
    (freeCut_cont n).measurable.coe_nnreal_ennreal)).mp hh
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [he,base_positive (inverseHaar target)] with u h hu
  have hu' : powerWeight (-3) u ≠ 0 := (ENNReal.ofReal_pos.mpr (rpow_pos_of_pos hu _)).ne'
  exact mul_eq_zero.mpr (Or.inr ((mul_eq_zero.mp h).resolve_left hu'))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioConstant -/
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
local instance bCountPalmTrioConstant : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioConstant : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioConstant : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioConstant : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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
open TwoCharge SequenceLaw
variable (A : SmoothBasis) {a : ℕ → ℝ} (hp : ∀ i, 0 < a i) (hs : ∀ i, a i < 2)
  (ht : Tendsto a atTop (𝓝 2))

def criticalVolume (n : ℕ) := ∫⁻ z, (freeTest n z : ℝ≥0∞) ∂endLaw A

include ht in
theorem volume_product_limit (n : ℕ) :
    criticalVolume A n ≠ ∞ ∧
    Tendsto (fun i => ENNReal.ofReal (scaledConstant (hp i) (hs i)) *
      freeVolume n (-(2 + 4/a i^2))) atTop (𝓝 (criticalVolume A n)) := by
  have he := slab_passage A hp hs ht n (freeTest n) (freeTest_supported n)
  simp_rw [parameter_identity] at he
  exact he

theorem freeVolume_pos {n : ℕ} (hn : 0 < criticalVolume A n) :
    0 < freeVolume n (-3) := by
  by_contra! h
  have hl := (volume_product_limit A approach_pos approach_lt approach_limit n).2
  simp_rw [volume_zero (nonpos_iff_eq_zero.mp h),mul_zero] at hl
  exact hn.ne (tendsto_nhds_unique tendsto_const_nhds hl)

def volumeRatio (n : ℕ) := (criticalVolume A n).toReal / (freeVolume n (-3)).toReal

include ht in
theorem volumeRatio_limit {n : ℕ} (hn : 0 < criticalVolume A n) :
    0 < volumeRatio A n ∧
    Tendsto (fun i => scaledConstant (hp i) (hs i)) atTop (𝓝 (volumeRatio A n)) := by
  obtain ⟨hu,hr⟩ := volume_product_limit A hp hs ht n
  obtain ⟨hv,hl⟩ := volume_passage n (exponent_limit ht)
  have he := (ENNReal.tendsto_toReal hu).comp hr
  have hj := (ENNReal.tendsto_toReal hv).comp hl
  have hd := ENNReal.toReal_pos (freeVolume_pos A hn).ne' hv
  refine ⟨div_pos (ENNReal.toReal_pos hn.ne' hu) hd, (he.div hj hd.ne').congr' ?_⟩
  filter_upwards [hj.eventually (lt_mem_nhds hd)] with i hi
  simp only [Pi.div_apply,Function.comp_apply,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (scaledConstant_pos _ _).le] at hi ⊢
  exact mul_div_cancel_right₀ _ hi.ne'

theorem normalization_limit :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℕ → ℝ} (hp : ∀ i, 0 < a i) (hs : ∀ i, a i < 2),
      Tendsto a atTop (𝓝 2) →
      Tendsto (fun i => scaledConstant (hp i) (hs i)) atTop (𝓝 C) := by
  obtain ⟨A⟩ := has_smooth_basis
  obtain ⟨n,hn⟩ := end_free_pos A
  refine ⟨volumeRatio A n,(volumeRatio_limit A approach_pos approach_lt approach_limit hn).1,?_⟩
  intro a hp hs ht
  exact (volumeRatio_limit A hp hs ht hn).2

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberSection -/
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
local instance bCountPalmFiberSection : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberSection : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberSection : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberSection : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

variable {X Y U : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [SecondCountableTopology Y] [RegularSpace Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y] [MeasurableSpace U]
  {F : U → X → Y}

def mapsSection (F : U → X → Y) (V : Set X) (K : Set Y) :=
  {u | MapsTo (F u) V K}

omit [RegularSpace Y] [SecondCountableTopology Y] in
theorem mapsSection_meas (hm : ∀ x, Measurable (fun u => F u x))
    (hc : ∀ u, Continuous (F u)) {V : Set X} (hv : IsOpen V) {K : Set Y} (hk : IsClosed K) :
    MeasurableSet (mapsSection F V K) := by
  obtain ⟨D,hD,hd⟩ := exists_countable_dense X
  have he : mapsSection F V K = ⋂ x ∈ V ∩ D, {u | F u x ∈ K} := by
    ext u
    simp only [mapsSection,mem_setOf_eq,mem_iInter]
    refine ⟨fun h x hx => h hx.1,fun h x hx => ?_⟩
    have hm' : V ∩ D ⊆ F u ⁻¹' K := fun y hy => h y hy
    exact closure_minimal hm' (hk.preimage (hc u)) (hd.open_subset_closure_inter hv hx)
  rw [he]
  exact MeasurableSet.biInter (hD.mono inter_subset_right) fun x _ => (hm x) hk.measurableSet

abbrev cells (X Y : Type*) [TopologicalSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [SecondCountableTopology Y] (G : Set Y) :=
  (↥(countableBasis X)) × {V : ↥(countableBasis Y) // closure V.val ⊆ G}

omit [MeasurableSpace Y] [OpensMeasurableSpace Y] [MeasurableSpace U] in
theorem sections_cover (hc : ∀ u, Continuous (F u)) (p : X → U)
    {G : Set Y} (hg : IsOpen G) :
    (fun x => F (p x) x) ⁻¹' G =
      ⋃ i : cells X Y G, i.1.val ∩ p ⁻¹' mapsSection F i.1.val (closure i.2.val.val) := by
  ext x
  simp only [mem_preimage,mem_iUnion,mem_inter_iff]
  constructor
  · intro hx
    obtain ⟨V,hv,hy,hc'⟩ := (isBasis_countableBasis Y).exists_closure_subset (hg.mem_nhds hx)
    obtain ⟨W,hw,hx',he⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp
      (((isOpen_of_mem_countableBasis hv).preimage (hc (p x))).mem_nhds (show x ∈ F (p x) ⁻¹' V from hy))
    exact ⟨(⟨W,hw⟩,⟨⟨V,hv⟩,hc'⟩),hx',fun _ h => subset_closure (he h)⟩
  · rintro ⟨i,hx,hm⟩
    exact i.2.property (hm hx)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberOpen -/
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
local instance bCountPalmFiberOpen : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberOpen : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberOpen : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberOpen : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

variable {X Y U : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [SecondCountableTopology Y] [RegularSpace Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y] [MeasurableSpace U]
  {F : U → X → Y}

variable [TopologicalSpace U] [OpensMeasurableSpace U] {p : X → U} (ρ : Measure U) [IsFiniteMeasure ρ] [ρ.OuterRegular]

theorem sections_open (hm : ∀ x, Measurable (fun u => F u x))
    (hc : ∀ u, Continuous (F u)) (hp : Continuous p)
    {G : Set Y} (hg : IsOpen G) {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ (W : Set X) (E : Set U), IsOpen W ∧ MeasurableSet E ∧ ρ E < ε ∧
      (fun x => F (p x) x) ⁻¹' G ⊆ W ∧
      W ⊆ (fun x => F (p x) x) ⁻¹' G ∪ p ⁻¹' E := by
  haveI : Countable (↥(countableBasis X)) := (countable_countableBasis X).to_subtype
  haveI : Countable (↥(countableBasis Y)) := (countable_countableBasis Y).to_subtype
  obtain ⟨δ,hd,hs⟩ := ENNReal.exists_pos_sum_of_countable' he (cells X Y G)
  let A := fun i : cells X Y G => mapsSection F i.1.val (closure i.2.val.val)
  have hA (i) : MeasurableSet (A i) :=
    mapsSection_meas hm hc (isOpen_of_mem_countableBasis i.1.property) isClosed_closure
  choose O ha ho _ ht using fun i =>
    (hA i).exists_isOpen_diff_lt (measure_ne_top ρ _) (hd i).ne'
  refine ⟨⋃ i, i.1.val ∩ p ⁻¹' O i, ⋃ i, O i \ A i,?_,?_,?_,?_,?_⟩
  · exact isOpen_iUnion fun i =>
      (isOpen_of_mem_countableBasis i.1.property).inter ((ho i).preimage hp)
  · exact MeasurableSet.iUnion fun i => (ho i).measurableSet.diff (hA i)
  · exact lt_of_le_of_lt ((measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum fun i => (ht i).le)) hs
  · rw [sections_cover hc p hg]
    exact iUnion_mono fun i => inter_subset_inter_right _ (preimage_mono (ha i))
  · intro x hx
    obtain ⟨i,hx,hy⟩ := mem_iUnion.mp hx
    by_cases h : p x ∈ A i
    · exact Or.inl (i.2.property (h hx))
    · exact Or.inr (mem_iUnion.mpr ⟨i,hy,h⟩)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberPort -/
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
local instance bCountPalmFiberPort : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberPort : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberPort : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberPort : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

variable {X Y U : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [SecondCountableTopology Y] [RegularSpace Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y] [MeasurableSpace U]
  {F : U → X → Y}

variable [TopologicalSpace U] [OpensMeasurableSpace U] {p : X → U}
    [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    (ρ : Measure U) [IsFiniteMeasure ρ] [ρ.OuterRegular]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}

theorem section_passage (hm : ∀ x, Measurable (fun u => F u x))
    (hc : ∀ u, Continuous (F u)) (hp : Continuous p)
    (hf : Measurable (fun x => F (p x) x))
    (hd : ∀ᶠ i in atTop, ∀ E, MeasurableSet E → (μ i).toMeasure (p ⁻¹' E) ≤ ρ E)
    (ht : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun i => (μ i).map hf.aemeasurable) atTop (𝓝 (ν.map hf.aemeasurable)) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat
  intro G hg
  apply le_of_forall_lt
  intro b₀ hb₀
  obtain ⟨b,hb₁,hb⟩ := exists_between hb₀
  refine hb₁.trans_le ?_
  have hb' := ENNReal.coe_lt_coe.mpr hb
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply hf hg.measurableSet] at hb'
  obtain ⟨ε,he,hs⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hb'
  obtain ⟨W,E,hw,hm',he',hsub,hcover⟩ :=
    sections_open ρ hm hc hp hg (ENNReal.coe_pos.mpr he).ne'
  have hi := hs.trans_le ((measure_mono hsub).trans
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hw))
  refine le_liminf_of_le ?_ ?_
  · exact isBoundedUnder_of ⟨1, by simp⟩ |>.isCoboundedUnder_ge
  filter_upwards [hd,eventually_lt_of_lt_liminf hi] with i h₁ h₂
  apply ENNReal.coe_le_coe.mp
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply hf hg.measurableSet]
  by_contra! hn
  exact h₂.not_ge ((measure_mono hcover).trans ((measure_union_le _ _).trans
    (add_le_add hn.le ((h₁ _ hm').trans he'.le))))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberPad -/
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
local instance bCountPalmFiberPad : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberPad : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberPad : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberPad : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

def fillUnit (ν : Perimeter) :=
  finite ν + (1 - (finite ν).mass) • PerimeterDraw.anchor.toFiniteMeasure

theorem fillUnit_ne (ν : Perimeter) : fillUnit ν ≠ 0 := by
  apply (fillUnit ν).mass_nonzero_iff.mp
  change (finite ν + (1 - (finite ν).mass) • PerimeterDraw.anchor.toFiniteMeasure) univ ≠ 0
  rw [FiniteMeasure.coeFn_add,Pi.add_apply,FiniteMeasure.smul_apply]
  change (finite ν).mass + (1 - (finite ν).mass) * PerimeterDraw.anchor.toFiniteMeasure.mass ≠ 0
  rw [ProbabilityMeasure.mass_toFiniteMeasure,mul_one]
  by_cases hh : (finite ν).mass = 0
  · simp [hh]
  · exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr hh) (le_self_add)).ne'

theorem fillUnit_test (ν : Perimeter) (f : BoundaryPoint →ᵇ ℝ≥0) :
    (fillUnit ν).testAgainstNN f = (finite ν).testAgainstNN f +
      (1 - (finite ν).mass) * PerimeterDraw.anchor.toFiniteMeasure.testAgainstNN f := by
  rw [← smul_eq_mul,← FiniteMeasure.smul_testAgainstNN_apply,← ENNReal.coe_inj,ENNReal.coe_add]
  simp only [FiniteMeasure.testAgainstNN_coe_eq,fillUnit,FiniteMeasure.toMeasure_add,
    lintegral_add_measure]

theorem fillUnit_cont : Continuous fillUnit := by
  have h : Continuous finite := continuous_id
  apply continuous_iff_continuousAt.mpr
  intro ν
  apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
  intro f
  simp_rw [fillUnit_test]
  exact (FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp (h.tendsto ν) f).add
    (((continuous_const.sub (FiniteMeasure.continuous_mass.comp h)).tendsto ν).mul_const _)

def restore (ν : Perimeter) := (fillUnit ν).normalize

theorem restore_cont : Continuous restore :=
  continuous_iff_continuousAt.mpr fun ν =>
    FiniteMeasure.tendsto_normalize_of_tendsto (fillUnit_cont.tendsto ν) (fillUnit_ne ν)

theorem restore_unit (ν : ProbabilityMeasure BoundaryPoint) :
    restore ν.toFiniteMeasure = ν := by
  change (ν.toFiniteMeasure + (1 - ν.toFiniteMeasure.mass) •
    PerimeterDraw.anchor.toFiniteMeasure).normalize = ν
  simp [ProbabilityMeasure.mass_toFiniteMeasure]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberUndo -/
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
local instance bCountPalmFiberUndo : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberUndo : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberUndo : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberUndo : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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
abbrev LiftedState := (ℝ × ℝ) × State
def undo (u : Parameters) (x : LiftedState) : Chart :=
  (x.1.1 • weyl target (x.2.1.1,u.2) - (x.1.2 * log u.1) • localCode oneImage,
    restore (dilate u.1.toNNReal⁻¹ (TripleAction.push u.2 target x.2.1.2)))

def rates (a : ℝ) := (boundaryCharge a,2/a)

theorem push_back (p q : Triple) (ν : Perimeter) : TripleAction.push q p (TripleAction.push p q ν) = ν := by
  rw [push_chain]
  have he : TripleAction.circle p p = id := by
    funext x
    have hh : TripleAction.edge p p (rim x) = rim x := Subtype.ext (TripleAction.same p (rim x).property.le)
    rw [circle,hh,rim.symm_apply_apply]
    rfl
  change (finite ν).map (TripleAction.circle p p) = finite ν
  rw [he]
  apply Subtype.ext
  exact Measure.map_id

theorem undo_embed {a : ℝ} (ha : 0 < a) {u : Parameters} (hu : 0 < u.1) (z : Chart) :
    undo u (rates a,embed target (weyl target) u.2 (putLength u.1 (coefficients a u.1,z))) = z := by
  apply Prod.ext
  · let w := (1 / boundaryCharge a) • (z.1 + (2/a * log u.1) • localCode oneImage)
    have he := change_inv target w (pre target target u.2)
    rw [pre_swap] at he
    change boundaryCharge a • change target (change target w (pre target target u.2)) u.2 -
      (2/a * log u.1) • localCode oneImage = z.1
    rw [he]
    unfold w
    rw [smul_smul,mul_one_div_cancel (charge_positive ha).ne',one_smul,add_sub_cancel_right]
  · change restore (dilate u.1.toNNReal⁻¹ (TripleAction.push u.2 target
      (TripleAction.push target u.2 (dilate u.1.toNNReal z.2.toFiniteMeasure)))) = z.2
    rw [push_back]
    change restore (u.1.toNNReal⁻¹ • (u.1.toNNReal • z.2.toFiniteMeasure)) = z.2
    rw [smul_smul,inv_mul_cancel₀ (Real.toNNReal_pos.mpr hu).ne',one_smul,restore_unit]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
