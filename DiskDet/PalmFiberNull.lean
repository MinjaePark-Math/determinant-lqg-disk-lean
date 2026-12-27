import DiskDet.PalmFiberUndo

/-! ## PalmFiberRead -/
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
local instance bCountPalmFiberRead : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberRead : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberRead : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberRead : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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


theorem undo_cont (u : Parameters) : Continuous (undo u) :=
  (continuous_fst.fst.smul ((weyl_cont target u.2).comp continuous_snd.fst.fst) |>.sub
    ((continuous_fst.snd.mul continuous_const).smul continuous_const)).prodMk
  (restore_cont.comp ((continuous_dilate _).comp
    (push_cont continuous_const continuous_const continuous_snd.fst.snd)))

theorem undo_meas : Measurable (Function.uncurry undo) := by
  refine Measurable.prodMk ?_ ?_
  · exact (measurable_snd.fst.fst.smul ((weyl_meas target).comp
      (measurable_snd.snd.fst.fst.prodMk measurable_fst.snd))).sub
      ((measurable_snd.fst.snd.mul measurable_fst.fst.log).smul measurable_const)
  · exact restore_cont.measurable.comp (dilation_cont.measurable.comp
      (measurable_fst.fst.real_toNNReal.inv.prodMk
        (push_cont continuous_fst.snd continuous_const continuous_snd.snd.fst.snd).measurable))

def readBack : LiftedState → Chart := (Function.uncurry undo) ∘ (fun x => ((params ∘ Prod.snd) x,id x))

theorem readBack_meas : Measurable readBack :=
  undo_meas.comp ((params_cont.measurable.comp measurable_snd).prodMk measurable_id)

theorem embedded_slice {a : ℝ} (ha : 0 < a) (hb : a < 2) {u : Parameters} (hu : 0 < u.1) :
    (markSlice ha hb u).toMeasure =
      (nearChart ha hb).toMeasure.map
        (fun z => embed target (weyl target) u.2 (putLength u.1 (coefficients a u.1,z))) := by
  have he (L : ℝ) (hL : 0 < L) :
      selected target (weyl_meas target) (disksAt a (radialChart ha hb)) L =
        atLength a L (radialChart ha hb) := by
    rw [selected_all target (weyl_meas target) (weyl_constants target) ha _ L hL,chart_resampling]
  rw [markSlice,transported_slice target (weyl_meas target) (weyl_action target),
    adjusted_eq target (weyl_meas target) he (criticalScale_pos hb) hu,atLength_eval,
    Measure.map_map (embed_meas target (weyl_meas target) _) (show Measurable (fun z => putLength u.1 (coefficients a u.1,z)) from
      (put_cont _).measurable.comp measurable_prodMk_left)]
  rfl

theorem undo_slice {a : ℝ} (ha : 0 < a) (hb : a < 2) {u : Parameters} (hu : 0 < u.1) :
    (markSlice ha hb u).toMeasure.map (fun z => readBack (rates a,z)) =
      (nearChart ha hb).toMeasure := by
  have he : (fun z => readBack (rates a,z)) =ᵐ[(markSlice ha hb u).toMeasure]
      (fun z => undo u (rates a,z)) := by
    filter_upwards [markSlice_fixed ha hb u hu] with z hz
    exact congrArg (fun v => undo v (rates a,z)) (Prod.ext hz.1 hz.2)
  rw [Measure.map_congr he,embedded_slice ha hb hu,
    Measure.map_map (show Measurable (fun z => undo u (rates a,z)) from
      (undo_cont u).measurable.comp measurable_prodMk_left)
      (show Measurable (fun z => embed target (weyl target) u.2 (putLength u.1 (coefficients a u.1,z))) from
        (embed_meas target (weyl_meas target) _).comp ((put_cont _).measurable.comp measurable_prodMk_left))]
  simp only [Function.comp_def,undo_embed ha hu]
  exact Measure.map_id

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberFinite -/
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
local instance bCountPalmFiberFinite : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberFinite : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberFinite : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberFinite : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

variable {a : ℝ} (ha : 0 < a) (hb : a < 2) (A : SmoothBasis) (n : ℕ)

theorem volume_finite (r : ℝ) : freeVolume n r ≠ ∞ := by
  have hc : ContinuousOn (fun u : Parameters => u.1 ^ r) (box n) :=
    continuousOn_fst.rpow continuousOn_const fun _ hu => Or.inl (box_positive hu).ne'
  obtain ⟨M,hM⟩ := ((box_compact target n).image_of_continuousOn hc).bddAbove
  haveI : IsLocallyFiniteMeasure markBase := base_local _
  have hπ := compact_parameter_mass target markBase n
  have hbox : MeasurableSet (box n) := measurableSet_Icc.prod
    (measurableSet_le measurable_const (spacing_cont.comp marks_cont).measurable)
  have hf : (∫⁻ u, (box n).indicator (fun _ => ENNReal.ofReal M) u ∂markBase) ≠ ∞ := by
    rw [lintegral_indicator hbox,setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hπ.ne
  refine ne_top_of_le_ne_top hf (lintegral_mono fun u => ?_)
  by_cases h : u ∈ box n
  · rw [indicator_of_mem h]
    have h₁ : (freeCut n u : ℝ≥0∞) ≤ 1 := by exact_mod_cast freeCut_le n u
    have h₂ : u.1 ^ r ≤ M := hM ⟨u,h,rfl⟩
    exact (mul_le_of_le_one_right (zero_le _) h₁).trans (ENNReal.ofReal_le_ofReal h₂)
  · rw [show freeCut n u = 0 from Classical.byContradiction (fun he => h (freeCut_support he))]
    simp

def restricted (μ : Measure State) :=
  μ.withDensity (fun z => (freeTest n z : ℝ≥0∞))

theorem restricted_mass (μ : Measure State) :
    restricted n μ univ = ∫⁻ z, (freeTest n z : ℝ≥0∞) ∂μ := by
  rw [restricted,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]

def nearPiece : FiniteMeasure State :=
  ⟨restricted n (nearLaw ha hb),⟨by
    rw [restricted_mass,parameter_identity]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr (volume_finite n _))⟩⟩

def endPiece : FiniteMeasure State :=
  ⟨restricted n (endLaw A),⟨by
    rw [restricted_mass]
    exact lt_top_iff_ne_top.mpr
      (volume_product_limit A approach_pos approach_lt approach_limit n).1⟩⟩

theorem nearPiece_mass : ((nearPiece ha hb n).mass : ℝ≥0∞) =
    ENNReal.ofReal (scaledConstant ha hb) * freeVolume n (-(2 + 4/a^2)) := by
  rw [FiniteMeasure.ennreal_mass]
  exact (restricted_mass n _).trans (parameter_identity ha hb n)

theorem endPiece_ne (hn : 0 < criticalVolume A n) : endPiece A n ≠ 0 := by
  intro h
  have he : (endPiece A n : Measure State) univ = criticalVolume A n := restricted_mass n _
  rw [h] at he
  exact hn.ne he

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberLift -/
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
local instance bCountPalmFiberLift : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberLift : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberLift : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberLift : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

local instance : Nonempty State := ⟨((0, (0 : FiniteMeasure BoundaryPoint)),target)⟩
variable (A : SmoothBasis) (n : ℕ) {a : ℕ → ℝ} (hp : ∀ i, 0 < a i) (hs : ∀ i, a i < 2)
  (ht : Tendsto a atTop (𝓝 2))

theorem cut_integral (μ : Measure State) (f : State →ᵇ ℝ≥0) :
    (∫⁻ z, (f z : ℝ≥0∞) ∂restricted n μ) =
      ∫⁻ z, ((freeTest n * f) z : ℝ≥0∞) ∂μ := by
  rw [restricted,lintegral_withDensity_eq_lintegral_mul _
    (freeTest n).continuous.measurable.coe_nnreal_ennreal f.continuous.measurable.coe_nnreal_ennreal]
  simp only [Pi.mul_apply,BoundedContinuousFunction.coe_mul,ENNReal.coe_mul]

include ht in
theorem piece_passage :
    Tendsto (fun i => nearPiece (hp i) (hs i) n) atTop (𝓝 (endPiece A n)) := by
  apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro f
  change Tendsto (fun i => ∫⁻ z, (f z : ℝ≥0∞) ∂restricted n (nearLaw (hp i) (hs i)))
    atTop (𝓝 (∫⁻ z, (f z : ℝ≥0∞) ∂restricted n (endLaw A)))
  simp_rw [cut_integral]
  refine (slab_passage A hp hs ht n _ ?_).2
  intro z hz
  simp [freeTest_supported n z hz]

def lifted (b : ℝ) (μ : FiniteMeasure State) : ProbabilityMeasure LiftedState :=
  (diracProba (rates b)).prod μ.normalize

theorem lifted_eq (b : ℝ) (μ : FiniteMeasure State) :
    (lifted b μ).toMeasure = μ.normalize.toMeasure.map (fun z => (rates b,z)) := by
  rw [lifted,ProbabilityMeasure.toMeasure_prod]
  rw [diracProba,ProbabilityMeasure.coe_mk,Measure.dirac_prod]

include ht in
theorem lift_passage (hn : 0 < criticalVolume A n) :
    Tendsto (fun i => lifted (a i) (nearPiece (hp i) (hs i) n)) atTop
      (𝓝 (lifted 2 (endPiece A n))) := by
  have hh : Tendsto (fun i => rates (a i)) atTop (𝓝 (rates 2)) := by
    have hq : Tendsto (fun i => boundaryCharge (a i)) atTop (𝓝 (boundaryCharge 2)) := by
      rw [show boundaryCharge 2 = 2 by norm_num [boundaryCharge]]
      exact charge_limit ht
    exact hq.prodMk_nhds (tendsto_const_nhds.div ht (by norm_num))
  exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((continuous_diracProba.continuousAt.tendsto.comp hh).prodMk_nhds
      (FiniteMeasure.tendsto_normalize_of_tendsto (piece_passage A n hp hs ht) (endPiece_ne A n hn)))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberMeasure -/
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
local instance bCountPalmFiberMeasure : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberMeasure : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberMeasure : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberMeasure : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

local instance : Nonempty State := ⟨((0, (0 : FiniteMeasure BoundaryPoint)),target)⟩
variable {a : ℝ} (ha : 0 < a) (hb : a < 2) (A : SmoothBasis) (n : ℕ)

theorem piece_apply {E : Set State} (he : MeasurableSet E) :
    (nearPiece ha hb n : Measure State) E =
      ENNReal.ofReal (scaledConstant ha hb) *
        ∫⁻ u, powerWeight (-(2 + 4/a^2)) u * (freeCut n u : ℝ≥0∞) *
          (markSlice ha hb u).toMeasure E ∂markBase := by
  let g := fun z => (freeTest n z : ℝ≥0∞)
  have hg : Measurable g := (freeTest n).continuous.measurable.coe_nnreal_ennreal
  change ((nearLaw ha hb).withDensity g) E = _
  rw [withDensity_apply _ he,← lintegral_indicator he,free_identity ha hb (hg.indicator he)]
  apply congrArg (ENNReal.ofReal (scaledConstant ha hb) * ·)
  apply lintegral_congr_ae
  filter_upwards [base_positive (inverseHaar target)] with u hu
  rw [mul_assoc,← setLIntegral_const,lintegral_indicator he]
  apply congrArg (_ * ·)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (markSlice_fixed ha hb u hu)] with z hz
  change (freeCut n (params z) : ℝ≥0∞) = _
  rw [show params z = u from Prod.ext hz.1 hz.2]

theorem lifted_apply (hne : nearPiece ha hb n ≠ 0) {E : Set LiftedState}
    (he : MeasurableSet E) :
    (lifted a (nearPiece ha hb n)).toMeasure E =
      (((nearPiece ha hb n).mass : ℝ≥0∞))⁻¹ *
        (nearPiece ha hb n : Measure State) ((fun z => (rates a,z)) ⁻¹' E) := by
  rw [lifted_eq,Measure.map_apply measurable_prodMk_left he,
    FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hne,
    Measure.coe_nnreal_smul_apply,ENNReal.coe_inv ((nearPiece ha hb n).mass_nonzero_iff.mpr hne)]

theorem lifted_read (hne : nearPiece ha hb n ≠ 0) :
    (lifted a (nearPiece ha hb n)).map readBack_meas.aemeasurable = nearChart ha hb := by
  apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
  intro E hE
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply readBack_meas hE,
    lifted_apply ha hb n hne (readBack_meas hE),
    piece_apply ha hb n (measurable_prodMk_left (readBack_meas hE))]
  have he (u : Parameters) (hu : 0 < u.1) :
      (markSlice ha hb u).toMeasure ((fun z => (rates a,z)) ⁻¹' (readBack ⁻¹' E)) =
        (nearChart ha hb).toMeasure E := by
    rw [← undo_slice ha hb hu]
    exact (Measure.map_apply (μ := (markSlice ha hb u).toMeasure)
      (show Measurable (fun z => readBack (rates a,z)) from readBack_meas.comp measurable_prodMk_left) hE).symm
  have hm := (nearPiece ha hb n).mass_nonzero_iff.mpr hne
  have hi := ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hm) ENNReal.coe_ne_top
  conv_rhs => rw [← one_mul ((nearChart ha hb).toMeasure E),← hi,mul_assoc,nearPiece_mass ha hb n,mul_assoc]
  rw [nearPiece_mass ha hb n]
  apply congrArg ((ENNReal.ofReal (scaledConstant ha hb) * freeVolume n (-(2 + 4/a^2)))⁻¹ * ·)
  apply congrArg (ENNReal.ofReal (scaledConstant ha hb) * ·)
  rw [freeVolume,← lintegral_mul_const' _ _ (measure_ne_top _ _)]
  apply lintegral_congr_ae
  filter_upwards [base_positive (inverseHaar target)] with u hu
  exact congrArg (fun v => powerWeight (-(2 + 4/a^2)) u * (freeCut n u : ℝ≥0∞) * v) (he u hu)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberDom -/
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
local instance bCountPalmFiberDom : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberDom : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberDom : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberDom : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

local instance : Nonempty State := ⟨((0, (0 : FiniteMeasure BoundaryPoint)),target)⟩
variable {a : ℝ} (ha : 0 < a) (hb : a < 2) (A : SmoothBasis) (n : ℕ)

theorem lift_dom (hne : nearPiece ha hb n ≠ 0) {g : Parameters → ℝ≥0∞}
    (hg : ∀ u, powerWeight (-(2 + 4/a^2)) u * (freeCut n u : ℝ≥0∞) ≤ g u)
    {E : Set Parameters} (he : MeasurableSet E) :
    (lifted a (nearPiece ha hb n)).toMeasure ((params ∘ Prod.snd) ⁻¹' E) ≤
      (freeVolume n (-(2 + 4/a^2)))⁻¹ * markBase.withDensity g E := by
  rw [lifted_apply ha hb n hne ((params_cont.measurable.comp measurable_snd) he)]
  change _ * (nearPiece ha hb n : Measure State) (params ⁻¹' E) ≤ _
  rw [piece_apply ha hb n (params_cont.measurable he),nearPiece_mass,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (scaledConstant_pos ha hb)).ne')
      (Or.inl ENNReal.ofReal_ne_top),mul_comm _ ((freeVolume n (-(2 + 4/a^2)))⁻¹),mul_assoc,
    ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr (scaledConstant_pos ha hb)).ne'
      ENNReal.ofReal_ne_top,withDensity_apply _ he,← lintegral_indicator he]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  apply lintegral_mono_ae
  filter_upwards [base_positive (inverseHaar target)] with u hu
  by_cases h : u ∈ E
  · rw [indicator_of_mem h]
    exact (mul_le_of_le_one_right (zero_le _) prob_le_one).trans (hg u)
  · have hh : (markSlice ha hb u).toMeasure (params ⁻¹' E) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [markSlice_fixed ha hb u hu] with z hz
      rwa [mem_preimage,show params z = u from Prod.ext hz.1 hz.2]
    rw [hh,mul_zero]
    exact zero_le _

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberBound -/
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
local instance bCountPalmFiberBound : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberBound : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberBound : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberBound : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

local instance : Nonempty State := ⟨((0, (0 : FiniteMeasure BoundaryPoint)),target)⟩
variable (A : SmoothBasis) (n : ℕ) {a : ℕ → ℝ} (hp : ∀ i, 0 < a i) (hs : ∀ i, a i < 2)
  (ht : Tendsto a atTop (𝓝 2))

include ht in
theorem piece_ne (hn : 0 < criticalVolume A n) :
    ∀ᶠ i in atTop, nearPiece (hp i) (hs i) n ≠ 0 := by
  have hm := (endPiece A n).mass_nonzero_iff.mpr (endPiece_ne A n hn)
  filter_upwards [(piece_passage A n hp hs ht).mass.eventually (isOpen_ne.mem_nhds hm)] with i hi
  exact (nearPiece (hp i) (hs i) n).mass_nonzero_iff.mp hi

include ht in
theorem projected_dom (hn : 0 < criticalVolume A n) :
    ∃ ρ : Measure Parameters, IsFiniteMeasure ρ ∧
      ∀ᶠ i in atTop, ∀ E, MeasurableSet E →
        (lifted (a i) (nearPiece (hp i) (hs i) n)).toMeasure ((params ∘ Prod.snd) ⁻¹' E) ≤ ρ E := by
  obtain ⟨g,hg,hb⟩ := volume_bound n
  obtain ⟨v,hv,hu⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp (freeVolume_pos A hn)
  rw [zero_add] at hu
  refine ⟨(v : ℝ≥0∞)⁻¹ • markBase.withDensity g,⟨?_⟩,?_⟩
  · rw [Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.coe_pos.mpr hv))
      (lt_top_iff_ne_top.mpr hg)
  filter_upwards [piece_ne A n hp hs ht hn,
    (volume_passage n (exponent_limit ht)).2.eventually (lt_mem_nhds hu),
    (exponent_limit ht).eventually (Icc_mem_nhds (by norm_num : (-4:ℝ) < -3)
      (by norm_num : (-3:ℝ) < -2))] with i hi hvol hex E hE
  rw [Measure.smul_apply,smul_eq_mul]
  exact (lift_dom (hp i) (hs i) n hi (hb hex) hE).trans
    (mul_le_mul_of_nonneg_right (ENNReal.inv_le_inv.mpr hvol.le) (zero_le _))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberChart -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmFiberChart : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberChart : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberChart : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberChart : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

local instance : Nonempty State := ⟨((0, (0 : FiniteMeasure BoundaryPoint)),target)⟩
variable (A : SmoothBasis) (n : ℕ) {a : ℕ → ℝ} (hp : ∀ i, 0 < a i) (hs : ∀ i, a i < 2)
  (ht : Tendsto a atTop (𝓝 2))

def chartAt := (lifted 2 (endPiece A n)).map readBack_meas.aemeasurable

theorem undo_fixed (x : LiftedState) : Measurable (fun u => undo u x) := by
  change Measurable (Function.uncurry undo ∘ (fun u => (u,x)))
  exact undo_meas.comp measurable_prodMk_right

theorem undo_joint : Measurable (fun x : LiftedState => undo ((params ∘ Prod.snd) x) x) := by
  change Measurable (Function.uncurry undo ∘ (fun x : LiftedState => ((params ∘ Prod.snd) x,x)))
  exact undo_meas.comp ((params_cont.measurable.comp measurable_snd).prodMk measurable_id')

theorem readBack_passage {μ : ℕ → ProbabilityMeasure LiftedState} {ν : ProbabilityMeasure LiftedState}
    (ρ : Measure Parameters) [IsFiniteMeasure ρ]
    (hd : ∀ᶠ i in atTop, ∀ E, MeasurableSet E →
      (μ i).toMeasure ((params ∘ Prod.snd) ⁻¹' E) ≤ ρ E)
    (h : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun i => (μ i).map readBack_meas.aemeasurable) atTop
      (𝓝 (ν.map readBack_meas.aemeasurable)) := by
  exact section_passage (F := undo) (p := params ∘ Prod.snd) (μ := μ) (ν := ν)
    ρ undo_fixed undo_cont (params_cont.comp continuous_snd) undo_joint hd h

include ht in
theorem chart_passage (hn : 0 < criticalVolume A n) :
    Tendsto (fun i => nearChart (hp i) (hs i)) atTop (𝓝 (chartAt A n)) := by
  obtain ⟨ρ,hρ,hd⟩ := projected_dom A n hp hs ht hn
  have h := readBack_passage ρ hd (lift_passage A n hp hs ht hn)
  exact h.congr' ((piece_ne A n hp hs ht hn).mono fun i hi => lifted_read (hp i) (hs i) n hi)

theorem combined_cont : Continuous (combined (A := ProbabilityMeasure BoundaryPoint) A localCode) :=
  (ProbabilityMeasure.continuous_map (continuous_combine localCode)).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_const.prodMk continuous_id))

include ht in
theorem full_passage (hn : 0 < criticalVolume A n) :
    Tendsto (fun i => combined A localCode (nearChart (hp i) (hs i))) atTop
      (𝓝 (combined A localCode (chartAt A n))) :=
  (combined_cont A).continuousAt.tendsto.comp (chart_passage A n hp hs ht hn)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberEndpoint -/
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
local instance bCountPalmFiberEndpoint : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberEndpoint : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberEndpoint : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberEndpoint : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

variable (A : SmoothBasis) (n : ℕ) {a : ℕ → ℝ} (hp : ∀ i, 0 < a i) (hs : ∀ i, a i < 2)
  (ht : Tendsto a atTop (𝓝 2))

def endIndex := (end_free_pos A).choose

theorem endIndex_pos : 0 < criticalVolume A (endIndex A) :=
  (end_free_pos A).choose_spec

def criticalChart := chartAt A (endIndex A)
def criticalConstant := volumeRatio A (endIndex A)

theorem criticalConstant_pos : 0 < criticalConstant A :=
  (volumeRatio_limit A approach_pos approach_lt approach_limit (endIndex_pos A)).1

include ht in
theorem criticalChart_limit :
    Tendsto (fun i => nearChart (hp i) (hs i)) atTop (𝓝 (criticalChart A)) :=
  chart_passage A _ hp hs ht (endIndex_pos A)

include ht in
theorem criticalConstant_limit :
    Tendsto (fun i => scaledConstant (hp i) (hs i)) atTop (𝓝 (criticalConstant A)) :=
  (volumeRatio_limit A hp hs ht (endIndex_pos A)).2

theorem chart_independent (B₀ : SmoothBasis) :
    criticalChart A = criticalChart B₀ :=
  tendsto_nhds_unique (criticalChart_limit A approach_pos approach_lt approach_limit)
    (criticalChart_limit B₀ approach_pos approach_lt approach_limit)

theorem constant_independent (B₀ : SmoothBasis) :
    criticalConstant A = criticalConstant B₀ :=
  tendsto_nhds_unique (criticalConstant_limit A approach_pos approach_lt approach_limit)
    (criticalConstant_limit B₀ approach_pos approach_lt approach_limit)

include ht in
theorem combined_passage (B₀ : SmoothBasis) :
    Tendsto (fun i => combined B₀ localCode (nearChart (hp i) (hs i))) atTop
      (𝓝 (combined B₀ localCode (criticalChart A))) :=
  (combined_cont B₀).continuousAt.tendsto.comp (criticalChart_limit A hp hs ht)

theorem radial_disk_endpoint :
    (∀ᵐ z ∂(criticalChart A).toMeasure, LocalHarmonic z.1) ∧
      DiskConclusions target 2 (criticalConstant A) (criticalChart A) (criticalJ A) ∧
      TranslationTail.Formula (modesLaw 2 (criticalChart A)).toMeasure
        (MobiusChart.second target) 2 2 (-1) := by
  obtain ⟨ν,c,_,_,hh,hl,hc,hd,hm⟩ := visit_endpoint A approach_pos approach_lt approach_limit
    (combined_passage A approach_pos approach_lt approach_limit A)
  have e : ν = criticalChart A := tendsto_nhds_unique hl
    (criticalChart_limit A approach_pos approach_lt approach_limit)
  have e' : c = criticalConstant A := tendsto_nhds_unique hc
    (criticalConstant_limit A approach_pos approach_lt approach_limit)
  subst ν c
  exact ⟨hh,hd,hm⟩

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberSplit -/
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
local instance bCountPalmFiberSplit : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberSplit : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberSplit : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberSplit : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

open SequenceLaw TwoCharge
variable (A B₀ : SmoothBasis)

theorem endpoint_split :
    (combined B₀ localCode (criticalChart A)).toMeasure.map (code B₀ localCoefficient) = SequenceLaw.source 1 ∧
    (combined B₀ localCode (criticalChart A)).toMeasure.map (split B₀ localCode localCoefficient) =
      (gaussianLaw B₀.e).toMeasure.prod (criticalChart A).toMeasure :=
  recover_joint B₀ localCoefficient_code ((radial_disk_endpoint A).1.mono fun _ hz =>
    (localHarmonic_iff _).mp hz)

theorem joint_chart_limit {a : ℕ → ℝ} (hp : ∀ i, 0 < a i) (hs : ∀ i, a i < 2)
    (ht : Tendsto a atTop (𝓝 2)) :
    Tendsto (fun i => (gaussianLaw B₀.e).prod (nearChart (hp i) (hs i))) atTop
      (𝓝 ((gaussianLaw B₀.e).prod (criticalChart A))) :=
  ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (criticalChart_limit A hp hs ht))

theorem critical_perimeter_haar {M : Measure Triple} (hm : DiskHaar target M)
    (D : SmoothBasis) {p : ℝ} (hp : 0 < p) :
    let L := localLaw B₀ p 2
    let μ := (perimeterLaw (criticalConstant A) 3).bind (surfaceLaw target D p 2 (criticalChart A))
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ M = c • imageHaar target ∧
      SigmaFinite (c⁻¹ • μ) ∧ Uniform L M (change target) (c⁻¹ • μ) (chartOf target) ∧
      ∀ δ, Uniform L M (change target) δ (chartOf target) → δ = c⁻¹ • μ := by
  have h := any_haar_mixture target hm B₀ D hp two_pos (radial_disk_endpoint A).2.1.2.1
  rw [show boundaryCharge 2 = 2 by norm_num [boundaryCharge],
    show 2 + 4 / (2:ℝ)^2 = 3 by norm_num] at h
  exact h

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberEdge -/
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
local instance bCountPalmFiberEdge : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberEdge : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberEdge : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberEdge : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

open PerimeterDimension

def edgeEquiv (p q : Triple) : B ≃ᵐ B where
  toFun := TripleAction.edge p q
  invFun := TripleAction.edge q p
  left_inv z := Subtype.ext (normalize_inverse p q z.property.le)
  right_inv z := Subtype.ext (normalize_inverse q p z.property.le)
  measurable_toFun := edge_meas p q
  measurable_invFun := edge_meas q p

theorem edge_dimH (p q : Triple) (S : Set B) :
    dimH (edgeEquiv p q '' S) ≤ dimH S := by
  apply dimH_image_le_of_locally_lipschitzOn
  intro x _
  have hh : ContDiffAt ℂ 1 (MobiusChart.normalize p q) x.val := by
    have hq : 0 < MobiusChart.scale p q :=
      div_pos (sub_pos.mpr q.property.2.2.2.2.2) (sub_pos.mpr p.property.2.2.2.2.2)
    unfold MobiusChart.normalize MobiusChart.diskMap
    apply ContDiffAt.div _ _ (den_ne_on_closed_disk p.property.1 hq x.property.le)
    · unfold num mid
      fun_prop
    · unfold den mid
      fun_prop
  obtain ⟨K,T,hT,he⟩ := hh.exists_lipschitzOnWith
  refine ⟨K,Subtype.val ⁻¹' T,mem_nhdsWithin_of_mem_nhds
    (continuous_subtype_val.continuousAt hT),?_⟩
  intro z hz w hw
  exact he (show z.val ∈ T from hz) (show w.val ∈ T from hw)

theorem edge_dimension_le (p q : Triple) (μ : Measure B) :
    fullMassDimension (μ.map (TripleAction.edge p q)) ≤ fullMassDimension μ := by
  let e := edgeEquiv p q
  change fullMassDimension (μ.map e) ≤ _
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun hn => ?_
  have hm := e.measurableEmbedding.measurableSet_image.mpr hs
  have he : μ.map e (e '' s)ᶜ = 0 := by
    rw [Measure.map_apply e.measurable hm.compl,preimage_compl,e.injective.preimage_image,hn]
  exact le_trans (iInf_le_of_le (e '' s) (iInf_le_of_le hm (iInf_le _ he))) (edge_dimH p q s)

theorem edge_dimension (p q : Triple) (μ : Measure B) :
    fullMassDimension (μ.map (TripleAction.edge p q)) = fullMassDimension μ := by
  refine le_antisymm (edge_dimension_le p q μ) ?_
  have h := edge_dimension_le q p (μ.map (TripleAction.edge p q))
  have he : (μ.map (TripleAction.edge p q)).map (TripleAction.edge q p) = μ :=
    (edgeEquiv p q).map_symm_map
  rwa [he] at h

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberTrace -/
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
local instance bCountPalmFiberTrace : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberTrace : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberTrace : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberTrace : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

open PerimeterDimension

def chartCircle (z : Chart) : ProbabilityMeasure B :=
  z.2.map rim.continuous.measurable.aemeasurable

theorem chartCircle_cont : Continuous chartCircle :=
  (ProbabilityMeasure.continuous_map rim.continuous).comp continuous_snd

theorem restore_mass_one (ν : Perimeter) (h : (finite ν).mass = 1) :
    (restore ν).toFiniteMeasure = finite ν := by
  have he : fillUnit ν = finite ν := by simp [fillUnit,h]
  have hm := (finite ν).self_eq_mass_smul_normalize
  rw [h,one_smul] at hm
  rw [restore,he]
  exact hm.symm

theorem readBack_circle (z : State) (hp : 0 < CriticalLocalization.mass z) :
    (chartCircle (readBack (rates 2,z))).toMeasure =
      ((finite z.1.2).mass⁻¹ : ℝ≥0) • (length z.1.2).map (TripleAction.edge z.2 target) := by
  have hm : (finite z.1.2).mass ≠ 0 := (NNReal.coe_pos.mp hp).ne'
  let ν := dilate (finite z.1.2).mass⁻¹ (TripleAction.push z.2 target z.1.2)
  have he : (finite ν).mass = 1 := by
    change ((finite z.1.2).mass⁻¹ • finite (TripleAction.push z.2 target z.1.2)).mass = 1
    rw [FiniteMeasure.mass,FiniteMeasure.smul_apply,smul_eq_mul]
    change (finite z.1.2).mass⁻¹ * (finite (TripleAction.push z.2 target z.1.2)).mass = 1
    rw [push_mass,inv_mul_cancel₀ hm]
  have hu : (readBack (rates 2,z)).2 = restore ν := by
    change restore (dilate (Real.toNNReal ((finite z.1.2).mass : ℝ))⁻¹
      (TripleAction.push z.2 target z.1.2)) = _
    rw [Real.toNNReal_coe]
  rw [chartCircle,ProbabilityMeasure.toMeasure_map,hu]
  change ((restore ν).toFiniteMeasure.toMeasure.map rim) = _
  rw [restore_mass_one ν he]
  change length (dilate (finite z.1.2).mass⁻¹ (TripleAction.push z.2 target z.1.2)) = _
  rw [length_dilate,push_length]
  rfl

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberNull -/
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
local instance bCountPalmFiberNull : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberNull : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberNull : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberNull : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

local instance : Nonempty State := ⟨((0, (0 : FiniteMeasure BoundaryPoint)),target)⟩
open PerimeterDimension
variable (A : SmoothBasis)

theorem chart_pull {P : Chart → Prop} (hm : MeasurableSet {z | P z})
    (h : ∀ᵐ z ∂endLaw A, P (readBack (rates 2,z))) :
    ∀ᵐ x ∂(criticalChart A).toMeasure, P x := by
  rw [criticalChart,chartAt,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff readBack_meas.aemeasurable hm).mpr
  rw [lifted_eq]
  apply (ae_map_iff measurable_prodMk_left.aemeasurable (readBack_meas hm)).mpr
  rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ (endPiece_ne A _ (endIndex_pos A))]
  apply Measure.ae_smul_measure
  exact (withDensity_absolutelyContinuous (endLaw A)
    (fun z => (freeTest (endIndex A) z : ℝ≥0∞))).ae_le h

theorem end_length_ae {P : Perimeter → Prop} (hm : MeasurableSet {ν | P ν})
    (h : ∀ c, ∀ᵐ x ∂Pstd, P (criticalJ A (common 2 c x))) :
    ∀ᵐ z ∂endLaw A, P z.1.2 := by
  unfold endLaw leftLaw
  apply Measure.ae_comp_of_ae_ae (measurable_fst.snd hm)
  apply ae_of_all
  intro c
  let ρ := sliceLaw 2 c (criticalJ_meas A)
  change ∀ᵐ z ∂(orderedLocal target ρ).toMeasure, P z.1.2
  have hp : ∀ᵐ z ∂(orderedLocal target ρ).toMeasure.map Prod.fst, P z.2 := by
    rw [orderedLocal_fst]
    have hh : Measurable (fun z : DiskPair => (localCode z.1,z.2)) :=
      (measurable_localCode.comp measurable_fst).prodMk measurable_snd
    apply (ae_map_iff hh.aemeasurable (measurable_snd hm)).mpr
    rw [show ρ = sliceLaw 2 c (criticalJ_meas A) from rfl,slice_common two_pos,TwoCharge.standard_source]
    exact (ae_map_iff ((record_measurable (criticalJ_meas A)).comp
      (common_meas 2 c)).aemeasurable (measurable_snd hm)).mpr (h c)
  exact ae_of_ae_map measurable_fst.aemeasurable hp

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
