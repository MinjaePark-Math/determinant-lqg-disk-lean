import DiskDet.PalmVisitPort

/-! ## PalmVisitCarrier -/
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
local instance bCountPalmVisitCarrier : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitCarrier : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitCarrier : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitCarrier : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]


theorem miss_tail (m : ℕ) {b c : ℝ} (hp : 0 < b) (hp' : b ≤ 1) (hc : 2*c+4*b < 2) :
    ∀ᵐ x ∂Pstd, x ∈ goodGrid m → ∀ᵐ z ∂(criticalCircle x : Measure B),
      ∀ᶠ j : ℕ in atTop, z ∈ ⋃ i, high c x j i := by
  obtain ⟨C,hC,h⟩ := miss_critical m hp hp' hc
  obtain ⟨N,hN⟩ := exists_nat_gt (2/b)
  let f := fun i : ℕ => (goodGrid m).indicator (missedMass c (i+N) criticalCircle)
  have hf (i) : Measurable (f i) := (missed_meas _ _ circle_spec.1).indicator (goodGrid_meas _)
  have hs : Summable (fun i : ℕ => C*exp (-(b^2/2)*((i+N:ℕ):ℝ))) := by
    simp_rw [Nat.cast_add,mul_add,exp_add,mul_comm (-(b^2/2)),exp_nat_mul]
    exact ((summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr
      (by nlinarith : -(b^2/2) < 0))).mul_right _).mul_left _
  have ht : (∫⁻ x, ∑' i, f i x ∂Pstd) ≠ ∞ := by
    rw [lintegral_tsum (fun i => (hf i).aemeasurable)]
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun i => ?_)
    unfold f
    rw [lintegral_indicator (goodGrid_meas _)]
    apply h
    push_cast
    nlinarith [(div_lt_iff₀ hp).mp hN,show 0 ≤ b*i by positivity]
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hf) ht] with x hx hg
  simp only [f,indicator_of_mem hg,missedMass] at hx
  have ha := ae_eventually_notMem (μ := (criticalCircle x : Measure B))
    (s := fun i => missed c (i+N) x) hx.ne
  filter_upwards [ha] with z hz
  obtain ⟨k,hk⟩ := eventually_atTop.mp hz
  filter_upwards [eventually_ge_atTop (k+N)] with j hj
  obtain ⟨i,hi,rfl⟩ : ∃ i, k ≤ i ∧ j = i+N := ⟨j-N,by omega,by omega⟩
  exact not_not.mp (hk i hi)

theorem critical_carrier {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∀ᵐ x ∂Pstd, ∀ᵐ z ∂(criticalCircle x : Measure B),
      ∀ᶠ j : ℕ in atTop, z ∈ ⋃ i, high c x j i := by
  have h (m) := miss_tail m (by linarith : 0 < (1-c)/4) (by linarith) (c := c) (by linarith)
  filter_upwards [ae_all_iff.mpr h,goodGrid_ae] with x hx hg
  obtain ⟨m,hm⟩ := hg
  exact hx m hm

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitDimension -/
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
local instance bCountPalmVisitDimension : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitDimension : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitDimension : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitDimension : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDimension

theorem visit_dimension_bound {c d : ℝ}
    (hc : 0 < c) (hc' : c < 1) (hd : 1-c^2 < d) :
    ∀ᵐ x ∂Pstd, fullMassDimension (criticalCircle x : Measure B) ≤ ENNReal.ofReal d := by
  have hd' : 0 < d := by nlinarith
  filter_upwards [net_cost_vanish hc hd,critical_carrier hc hc'] with x hx hy
  let S (k : ℕ) := ⋂ j ≥ k, ⋃ i, high c x j i
  have hS (k) : MeasurableSet (S k) := MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => MeasurableSet.iUnion (high_meas c x j)
  have hn (k) : μH[d] (S k) = 0 := by
    apply le_antisymm _ bot_le
    have H := Measure.hausdorffMeasure_le_liminf_sum d (S k) meshCost mesh_zero (high c x)
      (Eventually.of_forall (high_diam c x))
      ((eventually_ge_atTop k).mono fun j hj => iInter₂_subset j hj)
    exact H.trans ((liminf_le_liminf (Eventually.of_forall (net_cost_le c hd' x))).trans_eq hx)
  have hf : (criticalCircle x : Measure B) (⋃ k, S k)ᶜ = 0 := by
    filter_upwards [hy] with z hz
    obtain ⟨k,hk⟩ := eventually_atTop.mp hz
    exact mem_iUnion.mpr ⟨k,mem_iInter₂.mpr hk⟩
  have h0 : μH[d] (⋃ k, S k) = 0 := measure_iUnion_null hn
  have hE : fullMassDimension (criticalCircle x : Measure B) ≤ dimH (⋃ k, S k) :=
    iInf_le_of_le (⋃ k, S k) (iInf_le_of_le (MeasurableSet.iUnion hS) (iInf_le _ hf))
  refine hE.trans ?_
  rw [ENNReal.ofReal,Real.toNNReal_of_nonneg hd'.le]
  exact dimH_le_of_hausdorffMeasure_ne_top (d := ⟨d,hd'.le⟩) (h0.trans_ne ENNReal.zero_ne_top)

theorem critical_dimension :
    ∀ᵐ x ∂Pstd, fullMassDimension (criticalCircle x : Measure B) = 0 := by
  let a : ℝ := 2
  have ha : 0 < a := by norm_num [a]
  let ε := fun n : ℕ => 1 / ((n:ℝ)+1)
  let c := fun n => a/2 * (1-ε n/2)
  let d := fun n => 1-(c n)^2 + ε n
  have he (n) : 0 < ε n := by unfold ε; positivity
  have he' (n) : ε n ≤ 1 := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
  have hc (n) : 0 < c n := mul_pos (half_pos ha) (by linarith [he' n])
  have hc' (n) : c n < 1 := by unfold c a;linarith [he n]
  have hd (n) : 1-(c n)^2 < d n := lt_add_of_pos_right _ (he n)
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto c atTop (𝓝 (a/2)) := by
    simpa only [zero_div,sub_zero,mul_one] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub (ht.div_const 2)).const_mul (a/2)
  have hl : Tendsto d atTop (𝓝 (1-a^2/4)) := by
    simpa only [add_zero,div_pow,show (2:ℝ)^2 = 4 by norm_num] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub (ht'.pow 2)).add ht
  filter_upwards [ae_all_iff.mpr (fun n => visit_dimension_bound (hc n) (hc' n) (hd n))] with x hx
  have hh := ge_of_tendsto (ENNReal.tendsto_ofReal hl) (Eventually.of_forall hx)
  norm_num [a] at hh
  exact hh

theorem critical_normalized_dimension :
    ∀ᵐ x ∂Pstd, fullMassDimension (criticalCircle x).normalize.toMeasure =
      0 := by
  filter_upwards [critical_dimension,circle_spec.2.1] with x hd hs
  haveI := hs.2
  have hp := isOpen_univ.measure_pos (μ := (criticalCircle x : Measure B)) univ_nonempty
  have hn : criticalCircle x ≠ 0 := fun h => hp.ne' (by rw [h];rfl)
  rw [PerimeterDraw.normalized_eval _ hn]
  exact (dim_unit _ (measure_ne_top _ _)).trans hd
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitSamples -/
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
local instance bCountPalmVisitSamples : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitSamples : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitSamples : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitSamples : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

def visitPoint (x : Ω) := pointLaw (criticalRim x)

theorem visitPoint_meas : Measurable visitPoint := by
  suffices Measurable (fun x => (visitPoint x).toMeasure) from this.subtype_mk
  simp only [visitPoint,pointLaw_eq]
  exact PerimeterDraw.draw.measurable.comp rim_spec.1

theorem visitPoint_eq : ∀ᵐ x ∂Pstd, (visitPoint x).toMeasure =
    DiskDet.Boundary.unitPerimeter (criticalCircle x : Measure B) := by
  filter_upwards [rim_spec.2.1] with x hx
  rw [visitPoint,pointLaw_eq,draw_positive hx.1,criticalRim,Function.comp_apply,convertLength,
    pack_length]
  rfl

theorem visitPoint_diffuse : ∀ᵐ x ∂Pstd, NoAtoms (visitPoint x).toMeasure := by
  filter_upwards [circle_spec.2.1,visitPoint_eq] with x hh hx
  haveI := hh.1
  constructor
  intro z
  rw [hx,DiskDet.Boundary.unitPerimeter,Measure.smul_apply,measure_singleton,smul_zero]

def visitSamples := PerimeterSampling.markedLaw
  (⟨Pstd,inferInstance⟩ : ProbabilityMeasure Ω) visitPoint visitPoint_meas

theorem visit_distinct : ∀ᵐ z ∂visitSamples.toMeasure,
    z.2.1 ≠ z.2.2.1 ∧ z.2.1 ≠ z.2.2.2 ∧ z.2.2.1 ≠ z.2.2.2 :=
  PerimeterSampling.three_marks_distinct _ _ _ visitPoint_diffuse

def visitBoundary : ProbabilityMeasure (ProbabilityMeasure B) :=
  ⟨(Pstd).map visitPoint,Measure.isProbabilityMeasure_map visitPoint_meas.aemeasurable⟩

theorem visitBoundary_dimension :
    ∀ᵐ ν ∂visitBoundary.toMeasure, fullMassDimension ν.toMeasure = 0 := by
  apply (ae_map_iff visitPoint_meas.aemeasurable
    (measurable_fullMassDimension (measurableSet_singleton 0))).mpr
  filter_upwards [visitPoint_eq,critical_dimension] with x he hd
  rw [he,dim_unit _ (measure_ne_top _ _),hd]
  rfl

theorem visit_separation {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    (sub_boundary_law ha hb).toMeasure.MutuallySingular visitBoundary.toMeasure := by
  refine singular_of_fullMassDimension ?_ (sub_boundary_dimension ha hb) visitBoundary_dimension
  exact (ENNReal.ofReal_pos.mpr (by nlinarith : 0 < 1-a^2/4)).ne'

theorem visit_draw_limit {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)
    (ht : Tendsto a atTop (𝓝 2)) :
    CriticalLength.InProbability Pstd (fun i => tripleLaw ∘ nearLength (ha i) (hb i))
      (tripleLaw ∘ criticalRim) := by
  intro u hu
  obtain ⟨v,hv,hl⟩ := rim_spec.2.2 ha hb ht u hu
  refine ⟨v,hv,?_⟩
  filter_upwards [rim_spec.2.1,hl] with x hx hh
  exact (tripleLaw_continuousAt hx.1).tendsto.comp hh

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitLocal -/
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
local instance bCountPalmVisitLocal : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitLocal : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitLocal : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitLocal : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

def endLaw := leftLaw target 2 (criticalJ_meas A)

theorem endLaw_positive : ∀ᵐ z ∂endLaw A, 0 < CriticalLocalization.mass z :=
  left_positive target two_pos (criticalJ_meas A) (criticalJ_shift A) (criticalJ_good A)

theorem endLaw_window :
    ∃ n, 0 < CriticalLocalization.localized (endLaw A) n univ := by
  haveI : NeZero (endLaw A) := left_nonzero target two_pos (criticalJ_meas A)
  exact localized_positive _ (endLaw_positive A)

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def nearLaw := leftLaw target (boundaryCharge a)
  ((continuous_dilate (criticalScale a)).measurable.comp (radialJ_meas ha hb))

theorem nearLaw_finite (n : ℕ) :
    IsFiniteMeasure (CriticalLocalization.localized (nearLaw ha hb) n) :=
  left_finite target (charge_positive ha) _ n

def nearWindow (n : ℕ) : FiniteMeasure State :=
  ⟨_,nearLaw_finite ha hb n⟩

theorem window_passage {a : ℕ → ℝ} (hp : ∀ i, 0 < a i) (hs : ∀ i, a i < 2)
    (ht : Tendsto a atTop (𝓝 2)) (n : ℕ) :
    Tendsto (fun i => nearWindow (hp i) (hs i) n) atTop
      (𝓝 (finiteLeft target two_pos (criticalJ_meas A) n)) :=
  critical_left target n hp ht (fun i => criticalScale (a i)) (fun i => radialJ_meas (hp i) (hs i))
    (criticalJ_meas A) (fun i => radialJ_shift (hp i) (hs i)) (criticalJ_shift A)
    (criticalJ_limit A hp hs ht) (criticalJ_good A)

theorem window_mass_lower {a : ℕ → ℝ} (hp : ∀ i, 0 < a i) (hs : ∀ i, a i < 2)
    (ht : Tendsto a atTop (𝓝 2)) :
    ∃ n, ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, r ≤ ((nearWindow (hp i) (hs i) n).mass : ℝ) := by
  obtain ⟨A⟩ := has_smooth_basis
  obtain ⟨n,h⟩ := endLaw_window A
  let μ := finiteLeft target two_pos (criticalJ_meas A) n
  have he : 0 < (μ.mass : ℝ) := by
    apply NNReal.coe_pos.mpr
    apply pos_iff_ne_zero.mpr
    apply μ.mass_nonzero_iff.mpr
    intro hz
    change 0 < (μ : Measure State) univ at h
    rw [hz] at h
    exact (lt_irrefl _) h
  refine ⟨n,_,half_pos he,?_⟩
  exact (NNReal.continuous_coe.continuousAt.tendsto.comp
    (window_passage A hp hs ht n).mass).eventually (le_mem_nhds (half_lt_self he))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitFactor -/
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
local instance bCountPalmVisitFactor : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitFactor : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitFactor : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitFactor : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def scaledConstant := diskConstant ha hb * (criticalScale a : ℝ) ^ (2 * boundaryCharge a / a)

theorem scaledConstant_pos : 0 < scaledConstant ha hb :=
  mul_pos (diskConstant_pos ha hb) (Real.rpow_pos_of_pos (criticalScale_pos hb) _)

def markSlice := CriticalLocalization.transport (criticalScale a)
  (TripleAction.slice target (fieldView_meas (weyl_meas target)) (disksAt a (radialChart ha hb)))

theorem markSlice_meas : Measurable (markSlice ha hb) :=
  transport_meas _ (measurable_slice target _ (disksAt_meas _ _))

theorem markSlice_fixed (u : Parameters) (hu : 0 < u.1) :
    atParameters u (markSlice ha hb u) :=
  transport_parameters (criticalScale_pos hb) u
    (slice_parameters target _ (mass_from_selected target (weyl_meas target)
      (fun _ hL => fresh_marks ha hb hL)) _ (div_pos hu (criticalScale_pos hb)))

abbrev markBase := CriticalLocalization.base (inverseHaar target)

theorem near_factor :
    nearLaw ha hb = ENNReal.ofReal (scaledConstant ha hb) •
      rightLaw markBase (-(2 + 4/a^2)) (markSlice_meas ha hb) := by
  obtain ⟨A⟩ := has_smooth_basis
  apply rescale_embedding A target _ (diskConstant_pos ha hb).le (criticalScale_pos hb) ha
    (radialJ_meas ha hb)
    (measurable_slice target _ (disksAt_meas a (radialChart ha hb)))
  rw [selected_product target _ _ _ _ ha,chart_resampling]
  have he := radial_leftLaw ha hb
  rw [power,perimeter_exponent ha (show boundaryCharge a = 2/a + a/2 from rfl)] at he
  exact he

theorem mark_test (n : ℕ) (f : State →ᵇ ℝ) :
    (∫ z, f z ∂(nearWindow ha hb n : Measure State)) =
      scaledConstant ha hb * rightTest markBase n f (-(2 + 4/a^2)) (markSlice ha hb) := by
  exact (left_localized target (charge_positive ha)
    ((continuous_dilate _).measurable.comp (radialJ_meas ha hb)) n f).trans
    (test_of_law target (charge_positive ha) _ (base_positive _) (markSlice_meas ha hb)
      (scaledConstant_pos ha hb) (near_factor ha hb) n f)

theorem mark_mass (n : ℕ) :
    ((nearWindow ha hb n).mass : ℝ) =
      scaledConstant ha hb * rightTest markBase n 1 (-(2 + 4/a^2)) (markSlice ha hb) := by
  rw [← mark_test]
  change _ = ∫ _ : State, (1:ℝ) ∂(nearWindow ha hb n : Measure State)
  simp only [integral_const,smul_eq_mul,mul_one,
    Measure.real,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]

theorem mark_bound (n : ℕ) (f : State →ᵇ ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, r ∈ Icc (-4:ℝ) (-2) →
      ∀ {a : ℝ} (ha : 0 < a) (hb : a < 2), rightTest markBase n f r (markSlice ha hb) ≤ C := by
  obtain ⟨M,hM⟩ := box_power_bound n
  haveI : IsLocallyFiniteMeasure markBase := base_local _
  have hπ := compact_parameter_mass target markBase n
  have hbox : MeasurableSet (box n) := measurableSet_Icc.prod
    (measurableSet_le measurable_const (spacing_cont.comp marks_cont).measurable)
  let g := (box n).indicator (fun _ => M * ‖f‖)
  have hi : Integrable g markBase :=
    (integrable_indicator_iff hbox).mpr (integrableOn_const hπ.ne)
  refine ⟨|∫ u, g u ∂markBase|+1,by positivity,fun {r} hr {a} ha hb => ?_⟩
  unfold rightTest
  refine (le_abs_self _).trans (le_trans ?_
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hi
  filter_upwards [base_positive (inverseHaar target)] with u hu
  unfold g
  by_cases h : u ∈ box n
  · rw [indicator_of_mem h,norm_mul]
    exact mul_le_mul (hM u h _ hr) (right_bound n f _) (norm_nonneg _)
      ((norm_nonneg _).trans (hM u h _ hr))
  rw [indicator_of_notMem h,outside_box h (markSlice_fixed ha hb u hu),mul_zero,norm_zero]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitNormalization -/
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
local instance bCountPalmVisitNormalization : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitNormalization : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitNormalization : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitNormalization : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

variable {a : ℕ → ℝ} (hp : ∀ i, 0 < a i) (hs : ∀ i, a i < 2)
  (ht : Tendsto a atTop (𝓝 2))
include ht

theorem normalization_lower :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, r ≤ scaledConstant (hp i) (hs i) := by
  obtain ⟨n,r,hr,h⟩ := window_mass_lower hp hs ht
  obtain ⟨C,hC,hb⟩ := mark_bound n 1
  refine ⟨r/C,div_pos hr hC,?_⟩
  filter_upwards [h,(exponent_limit ht).eventually (Icc_mem_nhds
    (by norm_num : (-4:ℝ) < -3) (by norm_num : (-3:ℝ) < -2))] with i hi he
  rw [mark_mass] at hi
  exact (div_le_iff₀ hC).mpr (hi.trans (mul_le_mul_of_nonneg_left (hb he _ _)
    (scaledConstant_pos _ _).le))

theorem mark_test_limit (A : SmoothBasis) (n : ℕ) (f : State →ᵇ ℝ) :
    Tendsto (fun i => scaledConstant (hp i) (hs i) *
      rightTest markBase n f (-(2+4/a i^2)) (markSlice (hp i) (hs i))) atTop
      (𝓝 (∫ z, f z ∂CriticalLocalization.localized (endLaw A) n)) := by
  simp_rw [← mark_test]
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (window_passage A hp hs ht n) f

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioNoise -/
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
local instance bCountPalmTrioNoise : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioNoise : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioNoise : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioNoise : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]


def cloud (z : I → ℂ) (f : I → ℝ) (L : ℝ) :=
  {x : Ω | ∀ i, obs (z i) x ≤ L + f i}

def disturbed (z : I → ℂ) (f : I → ℝ) (v : ℂ) (s L : ℝ) :=
  {p : Ω × Ω | ∀ i, obs (z i) p.1 + s * obs v p.2 ≤ L + f i}

def multiplierCost (v : ℂ) (t : ℝ) :=
  ENNReal.ofReal (exp (t^2*K v v/2)) + ENNReal.ofReal (exp ((-t)^2*K v v/2))

theorem disturbed_meas [Countable I] (z : I → ℂ) (f : I → ℝ) (v : ℂ) (s L : ℝ) :
    MeasurableSet (disturbed z f v s L) := by
  simp only [disturbed,setOf_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_le
    (((obs_meas _).comp measurable_fst).add (measurable_const.mul ((obs_meas v).comp measurable_snd)))
    measurable_const

theorem disturbed_bound [Countable I] {z : I → ℂ} {f : I → ℝ} {v : ℂ} (hv : ‖v‖ < 1)
    {C : ℝ≥0∞} {t : ℝ} (h : ∀ L : ℝ, 0 ≤ L → Pstd (cloud z f L) ≤ C * ENNReal.ofReal (exp (t*L)))
    {s : ℝ} (hs : |s| ≤ 1) {L : ℝ} (hL : 0 ≤ L) :
    ((Pstd).prod Pstd) (disturbed z f v s L) ≤
      C * (ENNReal.ofReal (exp (t*L)) * multiplierCost v t) := by
  have hm (q : ℝ) : Measurable (fun x => ENNReal.ofReal (exp (q * obs v x))) :=
    (measurable_const.mul (obs_meas v)).exp.ennreal_ofReal
  rw [Measure.prod_apply_symm (disturbed_meas _ _ _ _ _),multiplierCost,
    ← exp_mean hv,← exp_mean hv,← lintegral_add_left (hm _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul _ ((measurable_const (a := ENNReal.ofReal (exp (t*L)))).mul
      ((hm t).add (hm (-t))))]
  apply lintegral_mono
  intro y
  refine (measure_mono ?_).trans ((h (L+|obs v y|) (by positivity)).trans ?_)
  · intro x hx i
    have hh : obs (z i) x + s*obs v y ≤ L + f i := hx i
    have hd : |s * obs v y| ≤ |obs v y| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hs
    linarith [(abs_le.mp hd).1]
  dsimp only
  rw [mul_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  gcongr
  rcases le_total 0 (obs v y) with hy|hy
  · rw [abs_of_nonneg hy]
    exact le_add_right le_rfl
  rw [abs_of_nonpos hy,mul_neg,← neg_mul]
  exact le_add_left le_rfl

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioComparison -/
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
local instance bCountPalmTrioComparison : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioComparison : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioComparison : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioComparison : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]


theorem disturbed_pair [Countable I] {w : I → ℂ} {z : ℕ → ℂ} (hw : ∀ i, ‖w i‖ < 1)
    (hz : ∀ i, ‖z i‖ < 1) {v : ℂ} (hv : ‖v‖ < 1) (hc : ∀ i j, K (w i) (z j) ≤ K v v)
    (f : I → ℝ) (g : ℕ → ℝ) (L : ℝ) :
    ((Pstd).prod Pstd) (disturbed w f v 1 L ∩ disturbed z g v (-1) L) ≤
    ((Pstd).prod Pstd) (disturbed w f v 1 L) * ((Pstd).prod Pstd) (disturbed z g v (-1) L) := by
  have hw' : Measurable (fun x i => obs (w i) x) := measurable_pi_lambda _ fun _ => obs_meas _
  have hz' : Measurable (fun x i => obs (z i) x) := measurable_pi_lambda _ fun _ => obs_meas _
  have ht := opposed_tilt (obs_meas v) (obs_tilts (fun _ : ℕ => v) (fun _ : ℕ => v)
    (fun _ => hv) (fun _ => hv)) hw' hz' (obs_tilts w z hw hz)
  have hx : Measurable (fun (p : Ω × Ω) i => obs (w i) p.1 + obs v p.2) :=
    measurable_pi_lambda _ fun _ => ((obs_meas _).comp measurable_fst).add ((obs_meas v).comp measurable_snd)
  have hy : Measurable (fun (p : Ω × Ω) i => obs (z i) p.1 - obs v p.2) :=
    measurable_pi_lambda _ fun _ => ((obs_meas _).comp measurable_fst).sub ((obs_meas v).comp measurable_snd)
  have hl : IsLowerSet (orthant (fun i => L + f i)) := fun _ _ h he i => (h i).trans (he i)
  have he := comparison hx hy (orthant_meas _)
    (fun j => ((obs_integrable (hz j)).comp_fst Pstd).sub ((obs_integrable hv).comp_snd Pstd))
    hl ht (fun i j => sub_nonpos.mpr (hc i j)) (fun j => L + g j)
  simp only [disturbed,one_mul,neg_mul,← sub_eq_add_neg]
  exact he

theorem cloud_pair [Countable I] {w : I → ℂ} {z : ℕ → ℂ} (hw : ∀ i, ‖w i‖ < 1)
    (hz : ∀ i, ‖z i‖ < 1) {v : ℂ} (hv : ‖v‖ < 1) (hc : ∀ i j, K (w i) (z j) ≤ K v v)
    (f : I → ℝ) (g : ℕ → ℝ) (L : ℝ) (q : ℕ) :
    Pstd (cloud w f L ∩ cloud z g L) * Pstd {y | |obs v y| ≤ (q:ℝ)} ≤
    ((Pstd).prod Pstd) (disturbed w f v 1 (L+q)) * ((Pstd).prod Pstd) (disturbed z g v (-1) (L+q)) := by
  rw [← Measure.prod_prod]
  refine (measure_mono ?_).trans (disturbed_pair hw hz hv hc f g _)
  rintro ⟨x,y⟩ ⟨⟨hx,hz'⟩,hy⟩
  have hh := abs_le.mp (show |obs v y| ≤ (q:ℝ) from hy)
  constructor
  · intro i
    change obs (w i) x + 1 * obs v y ≤ L+q+f i
    linarith [show obs (w i) x ≤ L+f i from hx i]
  · intro i
    change obs (z i) x + (-1) * obs v y ≤ L+q+g i
    linarith [show obs (z i) x ≤ L+g i from hz' i]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioCost -/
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
local instance bCountPalmTrioCost : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioCost : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioCost : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioCost : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]


theorem cloud_cost [Countable I] {v : ℂ} (hv : ‖v‖ < 1) (t r : ℝ) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧
      ∀ {w : I → ℂ} {z : ℕ → ℂ}, (∀ i, ‖w i‖ < 1) → (∀ i, ‖z i‖ < 1) →
      (∀ i j, K (w i) (z j) ≤ K v v) → ∀ {f : I → ℝ} {g : ℕ → ℝ} {C E : ℝ≥0∞},
      (∀ L : ℝ, 0 ≤ L → Pstd (cloud w f L) ≤ C * ENNReal.ofReal (exp (t*L))) →
      (∀ L : ℝ, 0 ≤ L → Pstd (cloud z g L) ≤ E * ENNReal.ofReal (exp (r*L))) →
      ∀ L : ℝ, 0 ≤ L → Pstd (cloud w f L ∩ cloud z g L) ≤
        (D*(C*E)) * ENNReal.ofReal (exp ((t+r)*L)) := by
  obtain ⟨q,hq⟩ := noise_band v
  let M := Pstd {x | |obs v x| ≤ (q:ℝ)}
  let A := (ENNReal.ofReal (exp (t*q))*multiplierCost v t) *
    (ENNReal.ofReal (exp (r*q))*multiplierCost v r)
  refine ⟨A*M⁻¹,ENNReal.mul_ne_top (by unfold A multiplierCost;finiteness) (ENNReal.inv_ne_top.mpr hq),?_⟩
  intro w z hw hz hc f g C E hf hg L hL
  have hh := (cloud_pair hw hz hv hc f g L q).trans
    (mul_le_mul' (disturbed_bound hv hf (by norm_num : |(1:ℝ)| ≤ 1) (by positivity))
      (disturbed_bound hv hg (by norm_num : |(-1:ℝ)| ≤ 1) (by positivity)))
  rw [show A*M⁻¹*(C*E)*ENNReal.ofReal (exp ((t+r)*L)) =
    (A*(C*E)*ENNReal.ofReal (exp ((t+r)*L)))*M⁻¹ by ac_rfl,
    ← div_eq_mul_inv,ENNReal.le_div_iff_mul_le (Or.inl hq) (Or.inl (measure_ne_top _ _))]
  refine hh.trans (le_of_eq ?_)
  unfold A
  simp only [mul_add,add_mul,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  ac_rfl

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioProduct -/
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
local instance bCountPalmTrioProduct : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioProduct : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioProduct : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioProduct : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]


def gridLine (d : ℝ) (i : ℕ) := slack i + 4 + d*i

theorem grid_single :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (w : B) {d : ℝ}, 0 < d → d ≤ 1/128 →
      ∀ L : ℝ, 0 ≤ L → Pstd (cloud (nearProbe w) (gridLine d) L) ≤
        (C*ENNReal.ofReal d)*ENNReal.ofReal (exp ((1/64)*L)) := by
  obtain ⟨C,hC,h⟩ := tiny_survival (by norm_num : (0:ℝ) < 1/128) (by norm_num)
  refine ⟨ENNReal.ofReal (C*exp (1/64)),ENNReal.ofReal_ne_top,?_⟩
  intro w d hd hd' L hL
  refine (measure_mono ?_).trans ((h w ⌈L⌉₊ hd hd').trans ?_)
  · intro x hx i
    have hi : obs (nearProbe w i) x ≤ L + gridLine d i := hx i
    unfold readAt fence
    unfold gridLine at hi
    linarith [Nat.le_ceil L]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show C*exp (1/64)*d*exp (1/64*L) = d*C*(exp (1/64)*exp (1/64*L)) by ring,
    ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [Nat.ceil_lt_add_one hL])) (by positivity)

def linked (v : ℂ) (w z : B) := ∀ i j, K (nearProbe w i) (nearProbe z j) ≤ K v v

def gridBand (d L : ℝ) (w : B) := cloud (nearProbe w) (gridLine d) L

theorem grid_double {v : ℂ} (hv : ‖v‖ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (w z : B), linked v w z → ∀ {d : ℝ}, 0 < d → d ≤ 1/128 →
      ∀ L : ℝ, 0 ≤ L → Pstd (gridBand d L w ∩ gridBand d L z) ≤
        (C*ENNReal.ofReal d^2)*ENNReal.ofReal (exp ((1/64+1/64)*L)) := by
  obtain ⟨A,hA,h⟩ := grid_single
  obtain ⟨D,hD,he⟩ := cloud_cost (I := ℕ) hv (1/64) (1/64)
  refine ⟨D*(A*A),by finiteness,?_⟩
  intro w z hw d hd hh L hL
  refine (he (nearProbe_lt w) (nearProbe_lt z) hw (h w hd hh) (h z hd hh) L hL).trans_eq ?_
  rw [sq];ac_rfl

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioTriple -/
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
local instance bCountPalmTrioTriple : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioTriple : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioTriple : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioTriple : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]


def pairProbe (w z : B) (j : Twig) := nearProbe (if j.2 then z else w) j.1

theorem pair_cloud (w z : B) (d L : ℝ) :
    cloud (pairProbe w z) (fun j => gridLine d j.1) L = gridBand d L w ∩ gridBand d L z := by
  ext x
  constructor
  · intro h
    exact ⟨fun i => h (i,false),fun i => h (i,true)⟩
  rintro ⟨hw,hz⟩ ⟨i,b⟩
  cases b
  · exact hw i
  exact hz i

theorem grid_triple {v : ℂ} (hv : ‖v‖ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (w z u : B), linked v w z → linked v w u → linked v z u →
      ∀ {d : ℝ}, 0 < d → d ≤ 1/128 → ∀ L : ℝ, 0 ≤ L →
      Pstd (gridBand d L w ∩ gridBand d L z ∩ gridBand d L u) ≤
        (C*ENNReal.ofReal d^3)*ENNReal.ofReal (exp ((3/64)*L)) := by
  obtain ⟨A,hA,h⟩ := grid_single
  obtain ⟨E,hE,he⟩ := grid_double hv
  obtain ⟨D,hD,hc⟩ := cloud_cost (I := Twig) hv (1/64+1/64) (1/64)
  refine ⟨D*(E*A),by finiteness,?_⟩
  intro w z u hw hz hu d hd hh L hL
  have hp (i) : ‖pairProbe w z i‖ < 1 := nearProbe_lt _ _
  have hs (i j) : K (pairProbe w z i) (nearProbe u j) ≤ K v v := by
    unfold pairProbe
    split
    · exact hu _ _
    exact hz _ _
  have ht (L : ℝ) (hl : 0 ≤ L) := he w z hw hd hh L hl
  simp_rw [← pair_cloud] at ht ⊢
  refine (hc hp (nearProbe_lt u) hs ht (h u hd hh) L hL).trans_eq ?_
  rw [show (1:ℝ)/64+1/64+1/64 = 3/64 by norm_num,pow_succ (ENNReal.ofReal d) 2]
  ac_rfl

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioLink -/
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
local instance bCountPalmTrioLink : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioLink : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioLink : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioLink : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]


def apart (n : ℕ) (w z : B) := exp (-(n:ℝ)) ≤ ‖z.val-w.val‖

def probeCenter (i : ℕ) (w : B) := gridPt i (gridIndex i w)

theorem center_close {n i : ℕ} (hi : n+10 ≤ i) (w : B) :
    ‖(probeCenter i w).val-w.val‖ ≤ exp (-(n:ℝ))/4 := by
  refine (grid_near i w).trans ?_
  have hh : (n:ℝ)+10 ≤ i := by exact_mod_cast hi
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp ((i:ℝ)-n)) (exp_pos (-(i:ℝ))).le
  rw [← exp_add,show (i:ℝ)-n+ -i = -(n:ℝ) by ring] at he
  nlinarith [exp_pos (-(i:ℝ))]

theorem center_apart {n i j : ℕ} {w z : B} (h : apart n w z)
    (hi : n+10 ≤ i) (hj : n+10 ≤ j) :
    exp (-(↑(n+10:ℕ):ℝ)-1) ≤ ‖(probeCenter j z).val-(probeCenter i w).val‖ := by
  have hp : exp (-(↑(n+10:ℕ):ℝ)-1) ≤ exp (-(n:ℝ))/2 := by
    push_cast
    rw [show -((n:ℝ)+10)-1 = -(n:ℝ) + -11 by ring,exp_add,exp_neg 11]
    have hh : (exp 11)⁻¹ ≤ (1:ℝ)/2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 11])
    linarith [mul_le_mul_of_nonneg_left hh (exp_pos (-(n:ℝ))).le]
  have ht := norm_sub_le_norm_sub_add_norm_sub z.val (probeCenter j z).val w.val
  rw [norm_sub_rev z.val (probeCenter j z).val] at ht
  unfold apart at h
  linarith [center_close hi w,center_close hj z,norm_sub_le_norm_sub_add_norm_sub
    (probeCenter j z).val (probeCenter i w).val w.val]

theorem apart_link {n : ℕ} {w z : B} (h : apart n w z) :
    linked (pt (n+10+2) baseRay) w z := by
  intro i j
  change K (pt i (probeCenter i w)) (pt j (probeCenter j z)) ≤ _
  by_cases hi : n+10 ≤ i
  · by_cases hj : n+10 ≤ j
    · have he := center_apart h hi hj
      have hn : probeCenter i w ≠ probeCenter j z := by
        intro hh
        rw [hh,sub_self,norm_zero] at he
        exact (exp_pos _).not_ge he
      exact cross_upper _ hn he i j
    rw [pt_diag]
    refine (K_le_time _ _ _ _).trans ?_
    push_cast
    linarith [show (j:ℝ) ≤ n+10 by exact_mod_cast le_of_not_ge hj]
  rw [kernel_symm,pt_diag]
  refine (K_le_time _ _ _ _).trans ?_
  push_cast
  linarith [show (i:ℝ) ≤ n+10 by exact_mod_cast le_of_not_ge hi]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
