import DiskDet.MarkedRadialTranslation
import DiskDet.DiskChartGroup
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import DiskDet.PalmLengthMixture
import DiskDet.CircleProcessLaw

/-! ## PalmHarmonicMark -/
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
local instance bCountPalmHarmonicMark : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmHarmonicMark : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmHarmonicMark : Nonempty B := ⟨unitMark⟩
local instance probPalmHarmonicMark : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

/-! An invariant single mark may be moved between the full and harmonic laws. -/
abbrev Joint := LocalDual × B

def moveMark (g : Triple) (z : Joint) :=
  (change target z.1 g,inverseEdge target g z.2)

def inverseMark (g : Triple) (z : Joint) :=
  (change target z.1 (pre target target g),edge target g z.2)

theorem move_cont (g : Triple) : Continuous (moveMark g) :=
  ((weyl_cont target g).comp continuous_fst).prodMk
    (edge_cont continuous_const continuous_const continuous_snd)

theorem inverse_cont (g : Triple) : Continuous (inverseMark g) :=
  ((weyl_cont target _).comp continuous_fst).prodMk
    (edge_cont continuous_const continuous_const continuous_snd)

theorem move_left (g : Triple) : Function.LeftInverse (inverseMark g) (moveMark g) :=
  fun z => Prod.ext (change_inv target z.1 g) (Subtype.ext (normalize_inverse g target z.2.property.le))

theorem harmonic_mark (A : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    (h : Marked (localLaw A p b) (change target) (inverseEdge target)) :
    Marked (harmonicLaw b) (change target) (inverseEdge target) := by
  obtain ⟨J,hJ,hg⟩ := h
  let f := Prod.map (TripleAction.extract A p) (id : B → B)
  have hf : Measurable f := (extract_meas A p).prodMap measurable_id
  refine ⟨J.map f,?_,fun g => ⟨(move_cont g).measurable,?_⟩⟩
  · rw [Measure.map_map measurable_fst hf,show Prod.fst ∘ f =
        TripleAction.extract A p ∘ Prod.fst from rfl,← Measure.map_map (extract_meas A p)
        measurable_fst,hJ,(extract_law_local A hp hb).map_eq]
  · have h₁ : MeasurePreserving Prod.fst J (localLaw A p b) := ⟨measurable_fst,hJ⟩
    have he : moveMark g ∘ f =ᵐ[J] f ∘ moveMark g := by
      filter_upwards [h₁.quasiMeasurePreserving.ae (extract_change target g A hp hb)] with z hz
      exact Prod.ext hz.symm rfl
    change (J.map f).map (moveMark g) = _
    rw [Measure.map_map (move_cont g).measurable hf,Measure.map_congr he,
      ← Measure.map_map hf (move_cont g).measurable,show J.map (moveMark g) = J from (hg g).map_eq]

theorem harmonic_marginal (A : SmoothBasis) {b : ℝ} (hb : 0 < b) :
    (harmonicLaw b).map (FourierRead b) = harmonicSource b := by
  rw [harmonicLaw,Measure.map_map (fourier_meas b) (localH_meas b)]
  exact (Measure.map_congr (show FourierRead b ∘ localH b =ᵐ[harmonicSource b] id from
    fourier_ae A hb)).trans Measure.map_id

theorem harm_sigma (A : SmoothBasis) {b : ℝ} (hb : 0 < b) : SigmaFinite (harmonicLaw b) := by
  apply SigmaFinite.of_map _ (fourier_meas b).aemeasurable
  rw [harmonic_marginal A hb]
  unfold harmonicSource TwoCharge.constantLaw Loops.coordinateLaw
  infer_instance

open ModeChange
theorem strict_mark {b : ℝ} (hb : 2 < b) :
    Marked (harmonicLaw b) (change target) (inverseEdge target) := by
  obtain ⟨a,⟨⟨ha,hl⟩,he⟩,_⟩ := (beta_iff b).mpr hb.le
  have h₀ : a < 2 := hl.lt_of_ne (by
    intro h
    rw [← he,h] at hb
    norm_num [ModeChange.boundaryCharge] at hb)
  obtain ⟨A⟩ := has_smooth_basis
  rw [← he]
  exact harmonic_mark A one_pos (charge_pos ha)
    (marked_local target A A one_pos ha (radial_joint_full ha h₀))

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitCriterion -/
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
local instance bCountPalmOrbitCriterion : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitCriterion : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitCriterion : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitCriterion : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

/-- Move the averaging operator to the other side of the pairing.
The action on fields is on the right and inversion preserves image Haar. -/
theorem orbit_pair {X G : Type} [MeasurableSpace X] [MeasurableSpace G]
    {M : Measure G} [SFinite M] {φ : X → G → X} {σ : G → G}
    (hc : Measurable (Function.uncurry φ)) (hsig : MeasurePreserving σ M M)
    (hinv : ∀ w g, φ (φ w g) (σ g) = w)
    {L : Measure X} [SigmaFinite L]
    (hi : ∀ g, MeasurePreserving (fun w => φ w g) L L)
    {f h : X → ℝ≥0∞} (hf : Measurable f) (hh : Measurable h) :
    (∫⁻ w, h w * orbit M φ f w ∂L) =
      ∫⁻ w, f w * orbit M φ h w ∂L := by
  have hs (w : X) : Measurable (fun g => φ w g) :=
    hc.comp ((show Measurable (fun _ : G => w) from measurable_const).prodMk measurable_id)
  have he (w : X) : f w * orbit M φ h w =
      ∫⁻ g, f w * h (φ w (σ g)) ∂M := by
    have hm : Measurable (fun g => h (φ w (σ g))) :=
      hh.comp ((hs w).comp hsig.measurable)
    rw [lintegral_const_mul _ hm]
    exact congrArg (fun r => f w * r) (hsig.lintegral_comp (hh.comp (hs w))).symm
  have ht (w : X) : h w * orbit M φ f w =
      ∫⁻ g, h w * f (φ w g) ∂M :=
    (lintegral_const_mul _ (hf.comp (hs w))).symm
  simp_rw [ht,he]
  have hm : Measurable (fun z : X × G => h z.1 * f (φ z.1 z.2)) :=
    (hh.comp measurable_fst).mul (hf.comp hc)
  have hn : Measurable (fun z : X × G =>
      f z.1 * h (φ z.1 (σ z.2))) :=
    (hf.comp measurable_fst).mul
      (hh.comp (hc.comp (measurable_id.prodMap hsig.measurable)))
  refine (lintegral_lintegral_swap hm.aemeasurable).trans (Eq.trans ?_
    (lintegral_lintegral_swap hn.aemeasurable).symm)
  apply lintegral_congr
  intro g
  let F := fun w => f w * h (φ w (σ g))
  have hF : Measurable F := hf.mul (hh.comp (hi (σ g)).measurable)
  refine Eq.trans ?_ ((hi g).lintegral_comp hF)
  apply lintegral_congr
  intro w
  simp only [hinv,mul_comm]

theorem action_slice {X G : Type} [MeasurableSpace X] [MeasurableSpace G]
    {φ : X → G → X} (hc : Measurable (Function.uncurry φ)) (w : X) :
    Measurable (φ w) := hc.comp (measurable_const.prodMk measurable_id)

theorem orbit_sufficient {L : Measure LocalDual} [SigmaFinite L]
    (hi : ∀ g, MeasurePreserving (fun w => change target w g) L L)
    {f : LocalDual → ℝ≥0∞} (hf : Measurable f) (hp : ∀ w, 0 < f w)
    (h : ∀ᵐ w ∂L, orbit (imageHaar target) (change target) f w ≠ ∞) :
    Embedded L (imageHaar target) (change target) (chartOf target) := by
  letI := groupAt target
  let O := orbit (imageHaar target) (change target)
  let r := fun w => (O f w)⁻¹ * f w
  have hr : Measurable r := (measurable_orbit (change_meas target) hf).inv.mul hf
  let δ := (L.withDensity r).map (forget target)
  have hu : uniformDisk target L δ := by
    intro F hF
    have hm := surface_meas target hF
    refine ⟨hm,?_⟩
    unfold δ
    rw [lintegral_map hm (forget_meas target),
      lintegral_withDensity_eq_lintegral_mul L hr (show Measurable
        (fun a => orbit (imageHaar target) (change target) F (chartOf target (forget target a)))
          from hm.comp (forget_meas target))]
    simp only [Pi.mul_apply,orbit_chart target hF]
    rw [orbit_pair (change_meas target) (pre_invariant target) (change_inv target) hi hF hr]
    apply lintegral_congr_ae
    filter_upwards [h] with w hw
    have he : O r w = 1 := by
      have hm' : Measurable (fun g => f (change target w g)) :=
        hf.comp (action_slice (change_meas target) w)
      change (∫⁻ g, (O f (change target w g))⁻¹ * f (change target w g) ∂imageHaar target) = 1
      simp_rw [show ∀ g, O f (change target w g) =
          O f w from fun g => orbit_invariant (left_preserving target target)
            (change_meas target) (change_comp target) hf w g]
      rw [lintegral_const_mul _ hm']
      exact ENNReal.inv_mul_cancel (orbit_ne_zero (change_meas target) hf hp w) hw
    change F w = F w * O r w
    rw [he,mul_one]
  exact ⟨δ,disk_sigma target hu,hu⟩

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmBalance -/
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
local instance bCountPalmBalance : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmBalance : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmBalance : Nonempty B := ⟨unitMark⟩
local instance probPalmBalance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

def weight (w : X →ᵇ ℝ≥0) (x : X) : ℝ≥0∞ := w x

theorem weight_meas (w : X →ᵇ ℝ≥0) : Measurable (weight w) :=
  w.continuous.measurable.coe_nnreal_ennreal

theorem undo (μ : Measure X) {w : X →ᵇ ℝ≥0} (hw : ∀ x, 0 < w x) :
    (μ.withDensity (weight w)).withDensity (weight w)⁻¹ = μ := by
  rw [← withDensity_mul μ (weight_meas w) (show Measurable (weight w)⁻¹ from (weight_meas w).inv),
    show weight w * (weight w)⁻¹ = 1 by
      funext x
      exact ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr (hw x).ne') ENNReal.coe_ne_top,
    withDensity_one]

def balance (w : X →ᵇ ℝ≥0) (T S : X → X) (P : Measure X) : Prop :=
  (P.withDensity (weight w ∘ T)).map T = P.withDensity (weight w ∘ S)

theorem balance_iff {T S : X → X} (ht : Measurable T) (hs : Measurable S)
    (hi : Function.LeftInverse S T) (w : X →ᵇ ℝ≥0) (μ : Measure X)
    (hw : ∀ x, 0 < w x) :
    balance w T S (μ.withDensity (weight w)) ↔ μ.map T = μ := by
  let v := weight w
  have hv := weight_meas w
  have hg : Measurable (v ∘ S * v) := (hv.comp hs).mul hv
  have he : (v ∘ S * v) ∘ T = v * (v ∘ T) := by
    funext x
    exact congrArg (fun y => v y * v (T x)) (hi x)
  have eq : (μ.withDensity (v * (v ∘ T))).map T =
      (μ.map T).withDensity (v ∘ S * v) := by
    rw [SequenceLaw.map_density_comp μ ht hg,he]
  unfold balance
  rw [← withDensity_mul μ hv (hv.comp ht),← withDensity_mul μ hv (hv.comp hs),eq,
    mul_comm (weight w) (weight w ∘ S)]
  constructor
  · intro h
    have hf (m : Measure X) : (m.withDensity (v ∘ S * v)).withDensity (v ∘ S * v)⁻¹ = m := by
      rw [← withDensity_mul m hg (show Measurable (v ∘ S * v)⁻¹ from hg.inv),show (v ∘ S * v) * (v ∘ S * v)⁻¹ = 1 by
        funext x
        exact ENNReal.mul_inv_cancel
          (mul_ne_zero (ENNReal.coe_ne_zero.mpr (hw (S x)).ne') (ENNReal.coe_ne_zero.mpr (hw x).ne'))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top),withDensity_one]
    exact (hf (μ.map T)).symm.trans ((congrArg
      (fun m : Measure X => m.withDensity (v ∘ S * v)⁻¹) h).trans (hf μ))
  · intro h
    rw [h]

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmHarmonicWindow -/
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
local instance bCountPalmHarmonicWindow : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmHarmonicWindow : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmHarmonicWindow : Nonempty B := ⟨unitMark⟩
local instance probPalmHarmonicWindow : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open TwoCharge
def windowReal (c : ℝ) := Real.exp (-(c^2))

def window : LocalDual →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun u => (windowReal (localRead average u)).toNNReal,by unfold windowReal; fun_prop⟩
    1 (by
      intro x y
      have he (u : LocalDual) : (windowReal (localRead average u)).toNNReal ≤ 1 := by
        simp [windowReal,sq_nonneg]
      exact (show dist ((windowReal (localRead average x)).toNNReal)
         ((windowReal (localRead average y)).toNNReal) ≤ 1 from by
        rw [NNReal.dist_eq,abs_le]
        constructor <;> linarith [show ((windowReal (localRead average x)).toNNReal : ℝ) ≤ 1 from
          he x,show ((windowReal (localRead average y)).toNNReal : ℝ) ≤ 1 from he y,
          NNReal.coe_nonneg ((windowReal (localRead average x)).toNNReal),
          NNReal.coe_nonneg ((windowReal (localRead average y)).toNNReal)]))

theorem window_pos (w : LocalDual) : 0 < window w :=
  Real.toNNReal_pos.mpr (Real.exp_pos _)

def reference := (Pstd).prod (volume : Measure ℝ)

def density (b : ℝ) (z : HarmonicSample) := Real.exp (-(b^2)*z.2 - z.2^2)

theorem density_meas (b : ℝ) : Measurable (density b) := by unfold density; fun_prop

def truncated (b : ℝ) := (harmonicLaw b).withDensity (weight window)

theorem window_eq {b : ℝ} (hb : 0 < b) :
    truncated b = (reference.withDensity (fun z => ENNReal.ofReal (density b z))).map
      (localH b) := by
  obtain ⟨A⟩ := has_smooth_basis
  rw [truncated,harmonicLaw,SequenceLaw.map_density_comp _ (localH_meas b) (weight_meas window)]
  apply congrArg (Measure.map (localH b))
  have he : weight window ∘ localH b =ᵐ[harmonicSource b]
      fun z => ENNReal.ofReal (windowReal z.2) := by
    filter_upwards [fourier_ae A hb] with z hz
    change ((windowReal (FourierRead b (localH b z)).2).toNNReal : ℝ≥0∞) = _
    rw [hz]
    rfl
  rw [withDensity_congr_ae he,harmonicSource,constantLaw,
    prod_withDensity_right (by fun_prop),← withDensity_mul _ (by fun_prop)
      (by unfold windowReal; fun_prop)]
  congr 1
  funext z
  simp only [Pi.mul_apply,density,windowReal,sub_eq_add_neg,
    Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmWindowLimit -/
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
local instance bCountPalmWindowLimit : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmWindowLimit : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmWindowLimit : Nonempty B := ⟨unitMark⟩
local instance probPalmWindowLimit : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

def major (z : HarmonicSample) := Real.exp 41 * Real.exp (-(1/2)*z.2^2)

theorem major_integrable : Integrable major reference :=
  ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul (Real.exp 41)).comp_snd Pstd

theorem major_bound {b : ℝ} (hb : 0 < b) (hu : b ≤ 3) (z : HarmonicSample) :
    density b z ≤ major z := by
  rw [density,major,← Real.exp_add,Real.exp_le_exp]
  have h₂ : b^2 ≤ 9 := by nlinarith
  nlinarith [sq_nonneg (b^2+z.2),mul_nonneg (show 0 ≤ 9-b^2 by linarith) (show 0 ≤ 9+b^2 by positivity)]

theorem density_integrable {b : ℝ} (hb : 0 < b) (hu : b ≤ 3) :
    Integrable (density b) reference := by
  apply major_integrable.mono' (density_meas b).aestronglyMeasurable
  filter_upwards with z
  rw [density,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact major_bound hb hu _

def finiteWindow {b : ℝ} (hb : 0 < b) (hu : b ≤ 3) : FiniteMeasure LocalDual :=
  ⟨truncated b,by
    rw [window_eq hb]
    haveI : IsFiniteMeasure (reference.withDensity (fun z => ENNReal.ofReal (density b z))) := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      exact (hasFiniteIntegral_iff_ofReal (f := density b)
        (ae_of_all _ (fun _ => (Real.exp_pos _).le))).mp (density_integrable hb hu).hasFiniteIntegral
    infer_instance⟩

theorem window_integral {b : ℝ} (hb : 0 < b) (hu : b ≤ 3) (f : LocalDual →ᵇ ℝ) :
    (∫ x, f x ∂(finiteWindow hb hu : Measure LocalDual)) =
      ∫ z, density b z * f (localH b z) ∂reference := by
  change (∫ x, f x ∂truncated b) = _
  rw [window_eq hb,integral_map (localH_meas b).aemeasurable
    f.continuous.measurable.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (density_meas b).ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [density,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]

theorem window_tendsto {b : ℕ → ℝ} (hp : ∀ n, 0 < b n) (hu : ∀ n, b n ≤ 3)
    (h : Tendsto b atTop (𝓝 2)) :
    Tendsto (fun n => finiteWindow (hp n) (hu n)) atTop
      (𝓝 (finiteWindow two_pos (by norm_num))) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp_rw [window_integral]
  apply tendsto_integral_of_dominated_convergence (fun z => major z * ‖f‖)
  · intro n
    exact ((density_meas _).mul (f.continuous.measurable.comp (localH_meas _))).aestronglyMeasurable
  · exact major_integrable.mul_const _
  · intro n
    filter_upwards with z
    rw [norm_mul,density,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (major_bound (hp n) (hu n) z) (f.norm_coe_le_norm _)
      (norm_nonneg _) ((Real.exp_pos _).le.trans (major_bound (hp n) (hu n) z))
  · filter_upwards with z
    have hw : Tendsto (fun n => localH (b n) z) atTop (𝓝 (localH 2 z)) :=
      localCode.continuous.continuousAt.tendsto.comp
        (((tendsto_const_nhds.div h (by norm_num)).smul_const _).add_const _)
    exact (((h.pow 2).neg.mul_const z.2).sub_const (z.2^2)).rexp.mul
      (f.continuous.continuousAt.tendsto.comp hw)

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitTest -/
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
local instance bCountPalmOrbitTest : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitTest : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitTest : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitTest : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

def finite_orbit (b : ℝ) : Prop :=
  ∀ᵐ w ∂harmonicLaw b, orbit (imageHaar target) (change target) (weight window) w ≠ ∞


theorem transfer_orbit {X G : Type} [MeasurableSpace X] [MeasurableSpace G]
    {L μ : Measure X} [SigmaFinite L] {M : Measure G} [SFinite M]
    {φ : X → G → X} (hc : Measurable (Function.uncurry φ))
    {e : X → X} (hm : MeasurePreserving e L μ)
    (he : ∀ g, ∀ᵐ w ∂L, e (φ w g) = φ (e w) g)
    (hd : MeasurableSet {z : X × X | z.1 = z.2})
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∀ᵐ w ∂μ, orbit M φ f w ≠ ∞) ↔
      ∀ᵐ w ∂L, orbit M φ (f ∘ e) w ≠ ∞ := by
  have heq : MeasurableSet {z : X × G | e (φ z.1 z.2) = φ (e z.1) z.2} :=
    hd.preimage ((hm.measurable.comp hc).prodMk (hc.comp (hm.measurable.prodMap measurable_id)))
  have h : ∀ᵐ w ∂L, ∀ᵐ g ∂M, e (φ w g) = φ (e w) g :=
    (Measure.ae_ae_comm (p := fun w g => e (φ w g) = φ (e w) g) heq).mpr (ae_of_all _ he)
  have ht : MeasurableSet {w | orbit M φ f w ≠ ∞} :=
    ((measurable_orbit (M := M) hc hf) (measurableSet_singleton ∞)).compl
  rw [← hm.map_eq,ae_map_iff (p := fun w => orbit M φ f w ≠ ∞) hm.measurable.aemeasurable ht]
  apply eventually_congr
  filter_upwards [h] with w hw
  have hu : orbit M φ f (e w) = orbit M φ (f ∘ e) w :=
    lintegral_congr_ae (hw.mono fun g hg => congrArg f hg.symm)
  rw [hu]

theorem orbit_transfer (A : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    finite_orbit b ↔ ∀ᵐ w ∂localLaw A p b,
      orbit (imageHaar target) (change target) (weight window ∘ TripleAction.extract A p) w ≠ ∞ := by
  letI := local_sigma A hp hb
  exact transfer_orbit (change_meas target) (extract_law_local A hp hb)
    (fun g => extract_change target g A hp hb)
    (isClosed_eq continuous_fst continuous_snd).measurableSet (weight_meas window)

theorem critical_embedding_iff (A : SmoothBasis) {p : ℝ} (hp : 0 < p) :
    Embedded (localLaw A p 2) (imageHaar target) (change target) (chartOf target) ↔
      finite_orbit 2 := by
  letI := local_sigma A hp two_pos
  letI := groupAt target
  have hm := (weight_meas window).comp (extract_meas A p)
  rw [orbit_transfer A hp two_pos]
  constructor
  · rintro ⟨δ,_,hu⟩
    apply orbit_ae_finite (left_preserving target target) (change_meas target)
      (change_comp target) hu hm
    have he := (extract_law_local A hp two_pos).lintegral_comp (weight_meas window)
    have ht := measure_lt_top (finiteWindow two_pos (by norm_num) : Measure LocalDual) univ
    change ((harmonicLaw 2).withDensity (weight window)) univ < ∞ at ht
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at ht
    exact ne_of_eq_of_ne he ht.ne
  · intro h
    exact orbit_sufficient (fun g => disk_invariant target g A hp two_pos) hm
      (fun w => ENNReal.coe_pos.mpr (window_pos _)) h

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitGaussian -/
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
local instance bCountPalmOrbitGaussian : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitGaussian : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitGaussian : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitGaussian : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

/-- The partial harmonic series gives a jointly measurable version even
off the event on which the series converges. -/
def series (x : Ω) (z : ℂ) : ℝ :=
  limUnder atTop (fun n : ℕ => ∑ j ∈ Finset.range n, x j * mode j z)

theorem series_meas : Measurable (Function.uncurry series) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  apply Measurable.stronglyMeasurable
  apply Finset.measurable_fun_sum
  intro i _
  exact ((measurable_pi_apply i).comp measurable_fst).mul
    ((continuous_mode i).measurable.comp measurable_snd)

def centerPoint (g : Triple) := normalize target g 0

theorem center_cont : Continuous centerPoint :=
  continuous_eval continuous_const continuous_id continuous_const (by intro; simp [Inside])

def levelAt (z : HarmonicSample) (g : Triple) :=
  series z.1 (centerPoint g) / 2 + z.2 + Real.log (1 - ‖centerPoint g‖^2)

theorem levelAt_meas : Measurable (Function.uncurry levelAt) := by
  have h : Measurable (fun z : HarmonicSample × Triple => centerPoint z.2) :=
    center_cont.measurable.comp measurable_snd
  exact (((series_meas.comp (measurable_fst.fst.prodMk h)).div_const _).add
    measurable_fst.snd).add (measurable_const.sub (h.norm.pow_const 2)).log

theorem orbit_read (g : Triple) :
    ∀ᵐ z ∂harmonicSource 2,
      localRead average (change target (localH 2 z) g) = levelAt z g := by
  obtain ⟨A⟩ := has_smooth_basis
  filter_upwards [moved_zero target g A two_pos,
    Measure.quasiMeasurePreserving_fst.ae gaussian_field_ae] with z hz h
  have he : series z.1 (centerPoint g) = field z.1 (centerPoint g) :=
    (h.1.tendsto_at (auto_map target g (mem_ball_self one_pos))).limUnder_eq
  rw [hz,levelAt,he,movedH,plainH,log_at_zero]
  rfl

theorem orbit_read_ae :
    ∀ᵐ z ∂harmonicSource 2, ∀ᵐ g ∂imageHaar target,
      localRead average (change target (localH 2 z) g) = levelAt z g := by
  haveI : SFinite (harmonicSource 2) := by
    unfold harmonicSource TwoCharge.constantLaw Loops.coordinateLaw
    infer_instance
  have hm := (localRead average).continuous.measurable.comp
    ((change_meas target).comp ((localH_meas 2).prodMap (measurable_id (α := Triple))))
  exact (Measure.ae_ae_comm (p := fun z g =>
    localRead average (change target (localH 2 z) g) = levelAt z g)
    (measurableSet_eq_fun hm levelAt_meas)).mpr (ae_of_all _ orbit_read)

theorem critical_gaussian_iff (A : SmoothBasis) {p : ℝ} (hp : 0 < p) :
    Embedded (localLaw A p 2) (imageHaar target) (change target) (chartOf target) ↔
      ∀ᵐ z ∂harmonicSource 2,
        (∫⁻ g, ENNReal.ofReal (Real.exp (-(levelAt z g)^2)) ∂imageHaar target) ≠ ∞ := by
  rw [critical_embedding_iff A hp,finite_orbit,harmonicLaw,
    ae_map_iff (p := fun w => orbit (imageHaar target) (change target) (weight window) w ≠ ∞)
      (localH_meas 2).aemeasurable
      ((measurable_orbit (M := imageHaar target) (change_meas target) (weight_meas window))
        (measurableSet_singleton ∞)).compl]
  apply eventually_congr
  filter_upwards [orbit_read_ae] with z hz
  apply not_congr
  apply iff_of_eq
  apply congrArg (fun u : ℝ≥0∞ => u = ∞)
  apply lintegral_congr_ae
  filter_upwards [hz] with g hg
  rw [← hg]
  rfl

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitArea -/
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
local instance bCountPalmOrbitArea : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitArea : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitArea : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitArea : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

def depth (z : ℂ) : ℝ := -Real.log (1 - ‖z‖^2)

theorem depth_meas : Measurable depth := by unfold depth; fun_prop

theorem depth_change (g : Triple) {z : ℂ} (hz : z ∈ D) :
    depth (normalize target g z) + Real.log ‖deriv (normalize target g) z‖ = depth z := by
  obtain ⟨u,a,hu,ha,he⟩ := normal_form target g
  have h := kernel_transport hu ha (mem_ball_zero_iff.mp hz) (mem_ball_zero_iff.mp hz)
  rw [← he hz, diagonal (mem_ball_zero_iff.mp (auto_map target g hz)),
    diagonal (mem_ball_zero_iff.mp hz), kernel_symm z a] at h
  have e : normalize target g =ᶠ[𝓝 z] automorphism u a :=
    he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  rw [e.deriv_eq,log_derivative_automorphism hu ha (mem_ball_zero_iff.mp hz)]
  unfold depth
  linarith

def areaWeight (z : ℂ) := ENNReal.ofReal (Real.exp (2 * depth z))

theorem area_meas : Measurable areaWeight :=
  ((measurable_const.mul depth_meas).exp).ennreal_ofReal

def hypArea : Measure ℂ := (volume.restrict D).withDensity areaWeight

instance hyp_sigma : SigmaFinite hypArea :=
  SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)

theorem area_jac (g : Triple) {z : ℂ} (hz : z ∈ D) :
    ENNReal.ofReal |(fderiv ℝ (normalize target g) z).det| *
      areaWeight (normalize target g z) = areaWeight z := by
  have hd := norm_pos_iff.mpr (deriv_normalize_ne_zero target g hz)
  rw [real_jacobian _ _ hz,abs_of_nonneg (sq_nonneg _)]
  unfold areaWeight
  rw [← ENNReal.ofReal_mul (sq_nonneg _),← depth_change g hz, mul_add,
    Real.exp_add,two_mul (Real.log _),Real.exp_add,Real.exp_log hd,← sq,mul_comm]

theorem area_change (g : Triple) (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂hypArea) =
      ∫⁻ z in D, areaWeight z * f (normalize target g z) := by
  have hj : InjOn (normalize target g) D := fun _ hx _ hy =>
    chart_inj target g (mem_ball_zero_iff.mp hx).le (mem_ball_zero_iff.mp hy).le
  have hd : ∀ x ∈ D, HasFDerivWithinAt (normalize target g)
      (fderiv ℝ (normalize target g) x) D x :=
    fun x hx => (((differentiableOn_normalize target g).differentiableAt
      (isOpen_ball.mem_nhds hx)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_ball hd hj
    (areaWeight * f)
  rw [disk_image] at h
  rw [hypArea,lintegral_withDensity_eq_lintegral_mul _ area_meas hf,h]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  rw [Pi.mul_apply,← mul_assoc,area_jac g hz]

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitShell -/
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
local instance bCountPalmOrbitShell : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitShell : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitShell : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitShell : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

theorem depth_pos_arg {z : ℂ} (hz : z ∈ D) : 0 < 1 - ‖z‖^2 := by
  nlinarith [mem_ball_zero_iff.mp hz,norm_nonneg z]

theorem depth_nonneg {z : ℂ} (hz : z ∈ D) : 0 ≤ depth z :=
  neg_nonneg.mpr (Real.log_nonpos (depth_pos_arg hz).le (sub_le_self _ (sq_nonneg _)))

theorem exp_depth {z : ℂ} (hz : z ∈ D) : Real.exp (-depth z) = 1 - ‖z‖^2 := by
  rw [depth,neg_neg,Real.exp_log (depth_pos_arg hz)]

theorem depth_lt_iff {z : ℂ} (hz : z ∈ D) (n : ℕ) :
    depth z < n ↔ ‖z‖ < radiusAt n := by
  rw [← neg_lt_neg_iff,← Real.exp_lt_exp,exp_depth hz,← r_time]
  constructor <;> intro h <;> nlinarith [norm_nonneg z,r_nonneg n]

def band (n : ℕ) := D \ ball (0 : ℂ) (radiusAt n)
def shell (n : ℕ) := {z : ℂ | z ∈ D ∧ (n:ℝ) ≤ depth z ∧ depth z < (n:ℝ)+1}

theorem band_meas (n : ℕ) : MeasurableSet (band n) :=
  measurableSet_ball.diff measurableSet_ball

theorem shell_meas (n : ℕ) : MeasurableSet (shell n) :=
  measurableSet_ball.inter ((measurableSet_le measurable_const depth_meas).inter
    (measurableSet_lt depth_meas measurable_const))

theorem mem_band_iff {z : ℂ} (hz : z ∈ D) (n : ℕ) :
    z ∈ band n ↔ (n:ℝ) ≤ depth z := by
  simp only [band, mem_diff,hz,true_and,mem_ball_zero_iff, ← depth_lt_iff hz,not_lt]

theorem shell_band (n : ℕ) : shell n ⊆ band n :=
  fun _ h => (mem_band_iff h.1 n).mpr h.2.1

theorem shell_cover : D = ⋃ n, shell n := by
  ext z
  rw [mem_iUnion]
  exact ⟨fun hz => ⟨⌊depth z⌋₊,hz,Nat.floor_le (depth_nonneg hz),Nat.lt_floor_add_one _⟩,
    fun ⟨_,h⟩ => h.1⟩

theorem band_volume (n : ℕ) :
    volume (band n) = ENNReal.ofReal (Real.exp (-(n:ℝ)) * Real.pi) := by
  have hsub : ball (0 : ℂ) (radiusAt n) ⊆ D := ball_subset_ball (r_lt n).le
  rw [band,measure_diff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    D,Complex.volume_ball,Complex.volume_ball,ENNReal.ofReal_one,one_pow,
    ← ENNReal.ofReal_pow (r_nonneg n),← ENNReal.sub_mul,← r_time,
    ENNReal.ofReal_mul (by nlinarith [r_lt n,r_nonneg n]),
    ENNReal.ofReal_sub _ (sq_nonneg _),ENNReal.ofReal_one]
  rw [← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]
  exact fun _ _ => ENNReal.coe_ne_top

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitGrid -/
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
local instance bCountPalmOrbitGrid : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitGrid : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitGrid : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitGrid : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

theorem bias_unit {w : ℂ} (hw : ‖w‖ < 1) :
    (∫⁻ x, bias 2 w x ∂Pstd) = 1 := by
  simpa using tilt_test (fun _ : Unit => w) (fun _ => hw) hw 2
    (F := fun _ => 1) measurable_const

def slack (n : ℕ) := 2 * log ((n:ℝ)+1)

theorem slack_mono {i j : ℕ} (h : i ≤ j) : slack i ≤ slack j :=
  mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by gcongr)) two_pos.le

theorem slack_nonneg (i : ℕ) : 0 ≤ slack i :=
  mul_nonneg two_pos.le (log_nonneg (by simp))

theorem slack_sum : Summable (fun n : ℕ => exp (-slack n)) := by
  have h : Summable (fun k : ℕ => 1 / ((k:ℝ)+1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply h.congr
  intro n
  rw [slack,exp_neg,two_mul,exp_add,exp_log (by positivity),sq,one_div]

def gridRead (j i : ℕ) := pt j (gridPt j i)
def gridCharge (j : ℕ) (x : Ω) :=
  ENNReal.ofReal (exp (-(j:ℝ)-slack j)) *
    ∑ i : Fin (gridSize j), bias 2 (gridRead j i) x

theorem gridCharge_meas (j : ℕ) : Measurable (gridCharge j) :=
  measurable_const.mul (Finset.measurable_fun_sum _ (fun _ _ => bias_meas _ _))

theorem gridCharge_estimate (j : ℕ) :
    (∫⁻ x, gridCharge j x ∂Pstd) ≤
      ENNReal.ofReal (exp (-slack j)) * ENNReal.ofReal (2*π+2) := by
  unfold gridCharge
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finset_sum _ (fun _ _ => bias_meas _ _)]
  simp only [gridRead, bias_unit (pt_lt _ _),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (grid_count j) (exp_pos _).le).trans ?_
  rw [← mul_assoc,mul_right_comm,← exp_add,show -(j:ℝ)-slack j+j = -slack j by ring]

theorem gridCharge_ae : ∀ᵐ x ∂Pstd, (∑' j, gridCharge j x) ≠ ∞ := by
  have ht : (∫⁻ x, ∑' j, gridCharge j x ∂Pstd) ≠ ∞ := by
    rw [lintegral_tsum (fun j => (gridCharge_meas j).aemeasurable)]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum gridCharge_estimate)
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top slack_sum.tsum_ofReal_ne_top ENNReal.ofReal_ne_top
  exact (ae_lt_top (Measurable.ennreal_tsum gridCharge_meas) ht).mono fun _ hx => hx.ne

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitBarrier -/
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
local instance bCountPalmOrbitBarrier : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitBarrier : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitBarrier : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitBarrier : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

def goodGrid (m : ℕ) := {x : Ω | ∀ j : ℕ, ∀ i : Fin (gridSize j),
  obs (gridRead j i) x ≤ 2*(j:ℝ) + slack j + m}

theorem goodGrid_meas (m : ℕ) : MeasurableSet (goodGrid m) := by
  simp only [goodGrid,setOf_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (obs_meas _) measurable_const

theorem gridCharge_lower (j : ℕ) (i : Fin (gridSize j)) (x : Ω) :
    ENNReal.ofReal (exp (obs (gridRead j i) x - (2*(j:ℝ)+slack j))) ≤ gridCharge j x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun i : Fin (gridSize j) => bias 2 (gridRead j i) x)
    (fun _ _ => zero_le _) (Finset.mem_univ i)) (zero_le _))
  unfold bias HalfPlane.tilt gridRead
  dsimp only
  rw [pt_diag,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))

theorem goodGrid_ae : ∀ᵐ x ∂Pstd, ∃ m, x ∈ goodGrid m := by
  filter_upwards [gridCharge_ae] with x hx
  obtain ⟨m,hm⟩ := exists_nat_gt (∑' j, gridCharge j x).toReal
  refine ⟨m,fun j i => ?_⟩
  have h := (gridCharge_lower j i x).trans
    (ENNReal.le_tsum (f := fun j => gridCharge j x) j)
  have ht := ENNReal.toReal_mono hx h
  rw [ENNReal.toReal_ofReal (exp_pos _).le] at ht
  linarith [Real.add_one_le_exp (obs (gridRead j i) x - (2*(j:ℝ)+slack j))]

def nearProbe (u : B) (j : ℕ) := gridRead j (gridIndex j u)

theorem nearProbe_lt (u : B) (j : ℕ) : ‖nearProbe u j‖ < 1 := pt_lt _ _

theorem nearProbe_K (u : B) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {j : ℕ}
    (hj : radiusAt j ≤ r) :
    2*(j:ℝ) - 4 ≤ K (nearProbe u j) (ray r u) := by
  let v := gridPt j (gridIndex j u)
  have hp : radiusAt j * r < 1 :=
    mul_lt_one_of_nonneg_of_lt_one_left (r_nonneg j) (r_lt j) hr'.le
  let y := ((radiusAt j * r : ℝ) : ℂ) * v.val
  have hd : 0 < ‖u.val - y‖ := by
    have h := norm_sub_norm_le u.val y
    rw [u.property,show ‖y‖ = radiusAt j * r from radial_norm
      (mul_nonneg (r_nonneg _) hr) v] at h
    exact (sub_pos.mpr hp).trans_le h
  have hb : ‖u.val - y‖ ≤ 3 * exp (-(j:ℝ)) := by
    have h := norm_sub_le_norm_sub_add_norm_sub u.val v.val y
    have ht := grid_near j u
    change ‖v.val-u.val‖ ≤ _ at ht
    unfold y at h
    rw [norm_sub_rev u.val v.val,← one_sub_mul,← Complex.ofReal_one,
      ← Complex.ofReal_sub,norm_mul,v.property,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hp)] at h
    nlinarith [r_time j,r_nonneg j]
  have h := log_le_log hd hb
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at h
  rw [K,nearProbe,gridRead,pt,ray,chord]
  change _ ≤ -2 * log ‖u.val-y‖
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

end MarkLimit

end DiskDet.TripleAction.Palm

end
end
