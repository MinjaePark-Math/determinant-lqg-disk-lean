import DiskDet.PalmCrossLength

/-! ## PalmCrossSign -/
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
local instance bCountPalmCrossSign : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossSign : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossSign : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossSign : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S}

theorem sign_of_tilt {H W : S → ℝ} (v : ℝ)
    (hp : ∀ x, 0 ≤ H x) (hi : Integrable H P)
    (hw : Measurable W) (hj : Integrable (fun x => W x * H x) P)
    (ht : ∀ s : ℝ, 0 < s →
      (∫⁻ x, ENNReal.ofReal (exp (s*W x - s^2*v/2)) * ENNReal.ofReal (H x) ∂P) ≤
      ∫⁻ x, ENNReal.ofReal (H x) ∂P) :
    (∫ x, W x * H x ∂P) ≤ 0 := by
  have h (s : ℝ) (hs : 0 < s) :
      (∫ x, W x * H x ∂P) ≤ s*v/2 * ∫ x, H x ∂P := by
    let G := fun x => exp (s*W x - s^2*v/2) * H x
    have hg : ∀ x, 0 ≤ G x := fun _ => mul_nonneg (exp_pos _).le (hp _)
    have ha : (∫⁻ x, ENNReal.ofReal (G x) ∂P) ≤ ∫⁻ x, ENNReal.ofReal (H x) ∂P := by
      simp only [G,ENNReal.ofReal_mul (exp_pos _).le]
      exact ht s hs
    have hf := (lintegral_ofReal_ne_top_iff_integrable hi.1 (ae_of_all _ hp)).mpr hi
    have hm : AEStronglyMeasurable G P :=
      ((measurable_const.mul hw).sub_const _).exp.aestronglyMeasurable.mul hi.1
    have hG := (lintegral_ofReal_ne_top_iff_integrable hm (ae_of_all _ hg)).mp
      (ne_top_of_le_ne_top hf ha)
    have he : (∫ x, G x ∂P) ≤ ∫ x, H x ∂P := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hi.1,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg) hm]
      exact ENNReal.toReal_mono hf ha
    have hh := (integral_mono ((hj.const_mul s).sub (hi.const_mul (s^2*v/2)) |>.add hi) hG
      (fun x => by
        change s * (W x * H x) - s^2*v/2 * H x + H x ≤ exp _ * H x
        nlinarith only [mul_le_mul_of_nonneg_right (add_one_le_exp (s*W x - s^2*v/2)) (hp x)])).trans he
    simp only [Pi.add_apply,Pi.sub_apply] at hh
    have hsub : Integrable (fun x => s * (W x * H x) - s^2*v/2 * H x) P :=
      (hj.const_mul s).sub (hi.const_mul _)
    rw [integral_add hsub hi,
      integral_sub (hj.const_mul s) (hi.const_mul _),integral_const_mul,integral_const_mul] at hh
    apply le_of_mul_le_mul_left _ hs
    linarith
  have h0 := (((show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
    tendsto_id.mono_left nhdsWithin_le_nhds).mul_const v).div_const 2).mul_const (∫ x, H x ∂P)
  simpa using ge_of_tendsto h0 (eventually_mem_nhdsWithin.mono fun s hs => h s hs)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossTilted -/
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
local instance bCountPalmCrossTilted : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossTilted : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossTilted : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossTilted : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
variable {X : S → I → ℝ} {Y : S → J → ℝ} {C : I → J → ℝ} {V : J → J → ℝ}

def tilts (P : Measure S) (X : S → I → ℝ) (Y : S → J → ℝ)
    (C : I → J → ℝ) (V : J → J → ℝ) : Prop :=
  ∀ j : J, ∀ s : ℝ, ∀ H : (I → ℝ) × (J → ℝ) → ℝ≥0∞, Measurable H →
    (∫⁻ x, HalfPlane.tilt s (V j j) (Y x j) * H (X x,Y x) ∂P) =
    ∫⁻ x, H ((fun i => X x i + s*C i j),fun k => Y x k + s*V k j) ∂P

theorem obs_tilts (w : I → ℂ) (z : J → ℂ) (hw : ∀ i, ‖w i‖ < 1) (hz : ∀ j, ‖z j‖ < 1) :
    tilts Pstd (fun x i => obs (w i) x) (fun x j => obs (z j) x)
      (fun i j => K (w i) (z j)) (fun k j => K (z k) (z j)) := by
  intro j s H hH
  let f : I ⊕ J → ℂ := Sum.elim w z
  have hf : ∀ i, ‖f i‖ < 1 := by rintro (i|k); exact hw i; exact hz k
  let g := fun y : (I ⊕ J) → ℝ => H ((fun i => y (.inl i)),fun k => y (.inr k))
  have hg : Measurable g := hH.comp (by fun_prop)
  have h := tilt_test f hf (hz j) (2*s) hg
  simp only [bias,show 2*s/2=s by ring] at h
  exact h

def mix (t : ℝ) (y z : J → ℝ) (j : J) := cos t * y j + sin t * z j
def speed (t : ℝ) (y z : J → ℝ) (j : J) := -sin t * y j + cos t * z j

theorem mix_meas (t : ℝ) : Measurable (fun p : (J → ℝ) × (J → ℝ) => mix t p.1 p.2) := by
  unfold mix
  fun_prop

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossProduct -/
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
local instance bCountPalmCrossProduct : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossProduct : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossProduct : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossProduct : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
variable {X : S → I → ℝ} {Y : S → J → ℝ} {C : I → J → ℝ} {V : J → J → ℝ}

theorem tilted_product (hx : Measurable X) (hy : Measurable Y) (ht : tilts P X Y C V)
    (j : J) (a b : ℝ) {H : (I → ℝ) × (J → ℝ) × (J → ℝ) → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ p, HalfPlane.tilt a (V j j) (Y p.1 j) * HalfPlane.tilt b (V j j) (Y p.2 j) *
      H (X p.1,Y p.1,Y p.2) ∂P.prod P) =
    ∫⁻ p, H ((fun i => X p.1 i + a*C i j),(fun k => Y p.1 k + a*V k j),
      fun k => Y p.2 k + b*V k j) ∂P.prod P := by
  have ht' (s : ℝ) : Measurable (fun x => HalfPlane.tilt s (V j j) (Y x j)) := by
    unfold HalfPlane.tilt
    fun_prop
  let F := fun q : (I → ℝ) × (J → ℝ) =>
    ∫⁻ y, H (q.1,q.2,fun k => Y y k + b*V k j) ∂P
  have hf : Measurable F := Measurable.lintegral_prod_right
    (hh.comp (by fun_prop))
  rw [lintegral_prod _ (by
    exact (((ht' a).comp measurable_fst).mul ((ht' b).comp measurable_snd) |>.mul
      (hh.comp (by fun_prop))).aemeasurable),
    lintegral_prod _ (by exact (hh.comp (by fun_prop)).aemeasurable)]
  refine Eq.trans ?_ (ht j a F hf)
  apply lintegral_congr
  intro x
  simp only [mul_assoc]
  rw [lintegral_const_mul' _ _ (show HalfPlane.tilt a (V j j) (Y x j) ≠ ∞ from ENNReal.ofReal_ne_top)]
  exact congrArg (_ * ·) (ht j b (fun q => H (X x,Y x,q.2)) (hh.comp (by fun_prop)))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossRotate -/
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
local instance bCountPalmCrossRotate : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossRotate : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossRotate : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossRotate : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
variable {X : S → I → ℝ} {Y : S → J → ℝ} {C : I → J → ℝ} {V : J → J → ℝ}

theorem tilt_speed (t s v y z : ℝ) :
    HalfPlane.tilt s v (-sin t*y+cos t*z) =
    HalfPlane.tilt (s*(-sin t)) v y * HalfPlane.tilt (s*cos t) v z := by
  unfold HalfPlane.tilt
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 2
  linear_combination (s^2*v/2) * sin_sq_add_cos_sq t

theorem rotate_tilt (hx : Measurable X) (hy : Measurable Y) (ht : tilts P X Y C V)
    (j : J) (t s : ℝ) {H : (I → ℝ) × (J → ℝ) → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ p, HalfPlane.tilt s (V j j) (speed t (Y p.1) (Y p.2) j) *
      H (X p.1,mix t (Y p.1) (Y p.2)) ∂P.prod P) =
    ∫⁻ p, H ((fun i => X p.1 i + s*(-sin t)*C i j),mix t (Y p.1) (Y p.2)) ∂P.prod P := by
  let F := fun q : (I → ℝ) × (J → ℝ) × (J → ℝ) => H (q.1,mix t q.2.1 q.2.2)
  have hf : Measurable F := hh.comp (measurable_fst.prodMk ((mix_meas t).comp measurable_snd))
  simp only [speed,tilt_speed]
  refine (tilted_product hx hy ht j (s*(-sin t)) (s*cos t) hf).trans ?_
  refine lintegral_congr fun p => ?_
  unfold F
  congr 2
  funext k
  unfold mix
  ring

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossSmooth -/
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
local instance bCountPalmCrossSmooth : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossSmooth : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossSmooth : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossSmooth : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def charge (n : ℕ) (b : J → ℝ) (y : J → ℝ) (j : J) :=
  exp ((n:ℝ)^2 * (y j - b j) - n)

def smooth (D : Finset J) (n : ℕ) (b : J → ℝ) (y : J → ℝ) :=
  exp (-(∑ j ∈ D, charge n b y j))

def weightAt (D : Finset J) (n : ℕ) (b : J → ℝ) (y : J → ℝ) (j : J) :=
  (n:ℝ)^2 * charge n b y j * smooth D n b y

theorem smooth_mem (D : Finset J) (n : ℕ) (b y : J → ℝ) :
    smooth D n b y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr
    (Finset.sum_nonneg (fun _ _ => (exp_pos _).le)))⟩

theorem weight_mem {D : Finset J} {j : J} (hj : j ∈ D) (n : ℕ) (b y : J → ℝ) :
    weightAt D n b y j ∈ Set.Icc (0:ℝ) ((n:ℝ)^2) := by
  have hp (k : J) : 0 < charge n b y k := exp_pos _
  refine ⟨mul_nonneg (by exact mul_nonneg (sq_nonneg _) (hp j).le) (smooth_mem D n b y).1,?_⟩
  rw [weightAt,smooth,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hh := Finset.single_le_sum (f := charge n b y) (fun k _ => (hp k).le) hj
  exact hh.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

theorem diff_mix (y z : J → ℝ) (t : ℝ) (j : J) :
    HasDerivAt (fun r => mix r y z j) (speed t y z j) t :=
  ((Real.hasDerivAt_cos t).mul_const (y j)).add ((Real.hasDerivAt_sin t).mul_const (z j))

theorem diff_smooth (D : Finset J) (n : ℕ) (b y z : J → ℝ) (t : ℝ) :
    HasDerivAt (fun r => smooth D n b (mix r y z))
      (∑ j ∈ D, -(speed t y z j * weightAt D n b (mix t y z) j)) t := by
  have h (j : J) (_ : j ∈ D) :
      HasDerivAt (fun r => charge n b (mix r y z) j)
        (charge n b (mix t y z) j * ((n:ℝ)^2 * speed t y z j)) t := by
    exact ((((diff_mix y z t j).sub_const (b j)).const_mul ((n:ℝ)^2)).sub_const (n:ℝ)).exp
  convert (HasDerivAt.fun_sum h).neg.exp using 1
  rw [mul_neg,Finset.mul_sum,Finset.sum_neg_distrib]
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [weightAt,smooth,Pi.neg_apply]
  ring

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossFlux -/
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
local instance bCountPalmCrossFlux : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossFlux : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossFlux : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossFlux : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
variable {X : S → I → ℝ} {Y : S → J → ℝ} {C : I → J → ℝ} {V : J → J → ℝ}

variable {A : Set (I → ℝ)}

def sectionWt (A : Set (I → ℝ)) (D : Finset J) (n : ℕ) (b : J → ℝ) (j : J)
    (p : (I → ℝ) × (J → ℝ)) :=
  A.indicator (1 : (I → ℝ) → ℝ) p.1 * weightAt D n b p.2 j

theorem section_meas (ha : MeasurableSet A) (D : Finset J) (n : ℕ) (b : J → ℝ) (j : J) :
    Measurable (sectionWt A D n b j) := by
  exact ((measurable_one.indicator ha).comp measurable_fst).mul
    (by unfold weightAt smooth charge; fun_prop :
      Measurable (fun p : (I → ℝ) × (J → ℝ) => weightAt D n b p.2 j))

theorem sec_mem (A : Set (I → ℝ)) {D : Finset J} (n : ℕ) (b : J → ℝ)
    {j : J} (hj : j ∈ D) (p : (I → ℝ) × (J → ℝ)) :
    sectionWt A D n b j p ∈ Set.Icc (0:ℝ) ((n:ℝ)^2) := by
  by_cases h : p.1 ∈ A
  · rw [sectionWt,indicator_of_mem h,Pi.one_apply,one_mul]
    exact weight_mem hj n b _
  rw [sectionWt,indicator_of_notMem h,zero_mul]
  exact ⟨le_rfl,sq_nonneg _⟩

def motion (X : S → I → ℝ) (Y : S → J → ℝ) (t : ℝ) (p : S × S) :=
  (X p.1,mix t (Y p.1) (Y p.2))

theorem motion_meas (hx : Measurable X) (hy : Measurable Y) (t : ℝ) :
    Measurable (motion X Y t) :=
  (hx.comp measurable_fst).prodMk
    ((mix_meas t).comp ((hy.comp measurable_fst).prodMk (hy.comp measurable_snd)))

def driftBound (Y : S → J → ℝ) (n : ℕ) (j : J) (p : S × S) :=
  (|Y p.1 j| + |Y p.2 j|)*(n:ℝ)^2

theorem drift_int (hi : ∀ j, Integrable (fun x => Y x j) P) (n : ℕ) (j : J) :
    Integrable (driftBound Y n j) (P.prod P) :=
  (((hi j).abs.comp_fst P).add ((hi j).abs.comp_snd P)).mul_const _

theorem speed_le (t : ℝ) (y z : J → ℝ) (j : J) :
    |speed t y z j| ≤ |y j| + |z j| := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_neg]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one t))
    (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one t))

def flux (X : S → I → ℝ) (Y : S → J → ℝ) (A : Set (I → ℝ)) (D : Finset J) (n : ℕ)
    (b : J → ℝ) (t : ℝ) (j : J) (p : S × S) :=
  speed t (Y p.1) (Y p.2) j * sectionWt A D n b j (motion X Y t p)

omit [MeasurableSpace S] in
theorem flux_bound (X : S → I → ℝ) (Y : S → J → ℝ) (A : Set (I → ℝ))
    {D : Finset J} (n : ℕ) (b : J → ℝ) (t : ℝ) {j : J} (hj : j ∈ D) (p : S × S) :
    ‖flux X Y A D n b t j p‖ ≤ driftBound Y n j p := by
  have h := sec_mem A n b hj (motion X Y t p)
  rw [flux,Real.norm_eq_abs,abs_mul,abs_of_nonneg h.1]
  exact mul_le_mul (speed_le _ _ _ _) h.2 h.1 (by positivity)

theorem flux_meas (hx : Measurable X) (hy : Measurable Y) (ha : MeasurableSet A)
    (D : Finset J) (n : ℕ) (b : J → ℝ) (t : ℝ) (j : J) :
    Measurable (flux X Y A D n b t j) := by
  unfold flux
  exact Measurable.mul (by unfold speed;fun_prop)
    ((section_meas ha D n b j).comp (motion_meas hx hy t))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossSlope -/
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
local instance bCountPalmCrossSlope : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossSlope : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossSlope : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossSlope : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
variable {X : S → I → ℝ} {Y : S → J → ℝ} {C : I → J → ℝ} {V : J → J → ℝ}

variable {A : Set (I → ℝ)}

theorem flux_int (hx : Measurable X) (hy : Measurable Y) (ha : MeasurableSet A)
    (hi : ∀ j, Integrable (fun x => Y x j) P) {D : Finset J} (n : ℕ) (b : J → ℝ) (t : ℝ)
    {j : J} (hj : j ∈ D) : Integrable (flux X Y A D n b t j) (P.prod P) :=
  (drift_int hi n j).mono' (flux_meas hx hy ha D n b t j).aestronglyMeasurable
    (ae_of_all _ (flux_bound X Y A n b t hj))

theorem flux_sign (hx : Measurable X) (hy : Measurable Y) (ha : MeasurableSet A)
    (hi : ∀ j, Integrable (fun x => Y x j) P) (hl : IsLowerSet A) (ht : tilts P X Y C V)
    (hc : ∀ i j, C i j ≤ 0) {D : Finset J} (n : ℕ) (b : J → ℝ) {t : ℝ} (hs : 0 ≤ sin t)
    {j : J} (hj : j ∈ D) : (∫ p, flux X Y A D n b t j p ∂P.prod P) ≤ 0 := by
  let F := sectionWt A D n b j
  have hm : Measurable F := section_meas ha D n b j
  have hf : Integrable (fun p => F (motion X Y t p)) (P.prod P) := by
    refine (integrable_const ((n:ℝ)^2)).mono' (hm.comp (motion_meas hx hy t)).aestronglyMeasurable ?_
    filter_upwards with p
    have h := sec_mem A n b hj (motion X Y t p)
    exact (Real.norm_of_nonneg h.1).le.trans h.2
  refine sign_of_tilt (V j j) (fun p => (sec_mem A n b hj (motion X Y t p)).1) hf
    (W := fun p : S × S => speed t (Y p.1) (Y p.2) j) (by unfold speed;fun_prop)
    (flux_int hx hy ha hi n b t hj) ?_
  intro s h
  refine (rotate_tilt hx hy ht j t s hm.ennreal_ofReal).le.trans ?_
  refine lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_
  have he : X p.1 ≤ fun i => X p.1 i + s*(-sin t)*C i j := by
    intro i
    exact le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos h.le (neg_nonpos.mpr hs)) (hc i j))
  unfold F sectionWt motion
  dsimp only
  by_cases h' : (fun i => X p.1 i + s*(-sin t)*C i j) ∈ A
  · rw [indicator_of_mem h',indicator_of_mem (hl he h'),Pi.one_apply,Pi.one_apply]
  rw [indicator_of_notMem h',zero_mul]
  exact (sec_mem A n b hj (motion X Y t p)).1

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossInterpolate -/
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
local instance bCountPalmCrossInterpolate : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossInterpolate : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossInterpolate : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossInterpolate : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
variable {X : S → I → ℝ} {Y : S → J → ℝ} {C : I → J → ℝ} {V : J → J → ℝ}

variable {A : Set (I → ℝ)}

def interpolate (X : S → I → ℝ) (Y : S → J → ℝ) (A : Set (I → ℝ))
    (D : Finset J) (n : ℕ) (b : J → ℝ) (t : ℝ) (p : S × S) :=
  A.indicator (1 : (I → ℝ) → ℝ) (X p.1) * smooth D n b (mix t (Y p.1) (Y p.2))

omit [MeasurableSpace S] in
theorem diff_interpolate (X : S → I → ℝ) (Y : S → J → ℝ) (A : Set (I → ℝ))
    (D : Finset J) (n : ℕ) (b : J → ℝ) (t : ℝ) (p : S × S) :
    HasDerivAt (fun r => interpolate X Y A D n b r p)
      (∑ j ∈ D, -flux X Y A D n b t j p) t := by
  convert (diff_smooth D n b (Y p.1) (Y p.2) t).const_mul
    (A.indicator (1 : (I → ℝ) → ℝ) (X p.1)) using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [flux,sectionWt,motion]
  ring

theorem interpolate_int (hx : Measurable X) (hy : Measurable Y) (ha : MeasurableSet A)
    (D : Finset J) (n : ℕ) (b : J → ℝ) (t : ℝ) :
    Integrable (interpolate X Y A D n b t) (P.prod P) := by
  refine (integrable_const (1:ℝ)).mono' ?_ ?_
  · unfold interpolate smooth charge mix
    have hh : Measurable (A.indicator (1 : (I → ℝ) → ℝ)) := measurable_one.indicator ha
    exact Measurable.aestronglyMeasurable (by fun_prop)
  filter_upwards with p
  by_cases h : X p.1 ∈ A
  · rw [interpolate,indicator_of_mem h,Pi.one_apply,one_mul]
    have he := smooth_mem D n b (mix t (Y p.1) (Y p.2))
    exact (Real.norm_of_nonneg he.1).le.trans he.2
  rw [interpolate,indicator_of_notMem h,zero_mul,norm_zero]
  exact zero_le_one

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossDerivative -/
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
local instance bCountPalmCrossDerivative : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossDerivative : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossDerivative : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossDerivative : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
variable {X : S → I → ℝ} {Y : S → J → ℝ} {C : I → J → ℝ} {V : J → J → ℝ}

variable {A : Set (I → ℝ)}

theorem integral_derivative (hx : Measurable X) (hy : Measurable Y) (ha : MeasurableSet A)
    (hi : ∀ j, Integrable (fun x => Y x j) P) (D : Finset J) (n : ℕ) (b : J → ℝ) (t : ℝ) :
    HasDerivAt (fun r => ∫ p, interpolate X Y A D n b r p ∂P.prod P)
      (∑ j ∈ D, -(∫ p, flux X Y A D n b t j p ∂P.prod P)) t := by
  have hm (r : ℝ) := interpolate_int (P := P) hx hy ha D n b r
  have he : Integrable (fun p => ∑ j ∈ D, driftBound Y n j p) (P.prod P) :=
    integrable_finset_sum D fun j _ => drift_int hi n j
  have hf (j) (hj : j ∈ D) : Integrable (fun p => -flux X Y A D n b t j p) (P.prod P) :=
    (flux_int hx hy ha hi n b t hj).neg
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := interpolate X Y A D n b) (x₀ := t)
    (F' := fun r p => ∑ j ∈ D, -flux X Y A D n b r j p)
    one_pos (Eventually.of_forall fun r => (hm r).1) (hm t) (integrable_finset_sum D hf).1
    (ae_of_all _ fun p r _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j hj => (norm_neg _).le.trans (flux_bound X Y A n b r hj p)))
    he (ae_of_all _ fun p r _ => diff_interpolate X Y A D n b r p)).2
  rw [integral_finset_sum D hf] at hd
  simpa only [integral_neg] using hd

theorem smooth_compare (hx : Measurable X) (hy : Measurable Y) (ha : MeasurableSet A)
    (hi : ∀ j, Integrable (fun x => Y x j) P) (hl : IsLowerSet A) (ht : tilts P X Y C V)
    (hc : ∀ i j, C i j ≤ 0) (D : Finset J) (n : ℕ) (b : J → ℝ) :
    (∫ p, interpolate X Y A D n b 0 p ∂P.prod P) ≤
    ∫ p, interpolate X Y A D n b (π/2) p ∂P.prod P := by
  let f := fun t => ∫ p, interpolate X Y A D n b t p ∂P.prod P
  have h : Differentiable ℝ f := fun t => (integral_derivative hx hy ha hi D n b t).differentiableAt
  have hf : MonotoneOn f (Icc 0 (π/2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) h.continuous.continuousOn h.differentiableOn ?_
    intro t h'
    obtain ⟨ht₁,ht₂⟩ := interior_subset h'
    have hs := sin_nonneg_of_nonneg_of_le_pi ht₁ (by linarith [pi_pos])
    rw [show deriv f t = _ from (integral_derivative hx hy ha hi D n b t).deriv]
    exact Finset.sum_nonneg fun j hj => neg_nonneg.mpr (flux_sign hx hy ha hi hl ht hc n b hs hj)
  exact hf ⟨le_rfl,by positivity⟩ ⟨by positivity,le_rfl⟩ (by positivity)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossOrthant -/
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
local instance bCountPalmCrossOrthant : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossOrthant : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossOrthant : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossOrthant : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def belowOn (D : Finset J) (b : J → ℝ) := {y : J → ℝ | ∀ j ∈ D, y j ≤ b j}

theorem below_meas [Countable J] (D : Finset J) (b : J → ℝ) : MeasurableSet (belowOn D b) := by
  simp only [belowOn,setOf_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply _) measurable_const

theorem smooth_limit (D : Finset J) (b y : J → ℝ) :
    Tendsto (fun n => smooth D n b y) atTop (𝓝 ((belowOn D b).indicator (1 : (J → ℝ) → ℝ) y)) := by
  by_cases h : y ∈ belowOn D b
  · rw [indicator_of_mem h,Pi.one_apply]
    have ht (j : J) (hj : j ∈ D) : Tendsto (fun n => charge n b y j) atTop (𝓝 0) := by
      apply tendsto_exp_atBot.comp
      refine tendsto_atBot_mono (g := fun n : ℕ => -(n:ℝ)) (fun n => ?_)
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (n:ℝ)) (sub_nonpos.mpr (h j hj))]
    simpa only [smooth,Finset.sum_const_zero,neg_zero,exp_zero] using (tendsto_finset_sum D ht).neg.rexp
  rw [indicator_of_notMem h]
  unfold belowOn at h
  simp only [mem_setOf_eq,not_forall,not_le] at h
  obtain ⟨j,hj,hj'⟩ := h
  have hg : Tendsto (fun n : ℕ => (n:ℝ)^2 * (y j - b j) - n) atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_natCast_atTop_atTop
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2 / (y j-b j)))] with n hn
    rw [div_le_iff₀ (sub_pos.mpr hj')] at hn
    nlinarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) n)]
  have ht : Tendsto (fun n => ∑ k ∈ D, charge n b y k) atTop atTop :=
    tendsto_atTop_mono (fun n => Finset.single_le_sum
      (f := charge n b y) (fun _ _ => (exp_pos _).le) hj) (tendsto_exp_atTop.comp hg)
  exact tendsto_exp_neg_atTop_nhds_zero.comp ht

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossHard -/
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
local instance bCountPalmCrossHard : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossHard : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossHard : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossHard : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
variable {X : S → I → ℝ} {Y : S → J → ℝ} {C : I → J → ℝ} {V : J → J → ℝ}

variable {A : Set (I → ℝ)} [Countable J]

def hit (X : S → I → ℝ) (Y : S → J → ℝ) (A : Set (I → ℝ))
    (D : Finset J) (b : J → ℝ) (t : ℝ) :=
  {p : S × S | X p.1 ∈ A ∧ mix t (Y p.1) (Y p.2) ∈ belowOn D b}

theorem interpolate_limit (hx : Measurable X) (hy : Measurable Y) (ha : MeasurableSet A)
    (D : Finset J) (b : J → ℝ) (t : ℝ) :
    Tendsto (fun n => ∫ p, interpolate X Y A D n b t p ∂P.prod P)
      atTop (𝓝 ((P.prod P).real (hit X Y A D b t))) := by
  have hh : MeasurableSet (hit X Y A D b t) :=
    (motion_meas hx hy t) (ha.prod (below_meas D b))
  rw [← integral_indicator_one hh]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (interpolate_int hx hy ha D n b t).1) (integrable_const _)
  · intro n
    filter_upwards with p
    by_cases h : X p.1 ∈ A
    · rw [interpolate,indicator_of_mem h,Pi.one_apply,one_mul]
      have he := smooth_mem D n b (mix t (Y p.1) (Y p.2))
      exact (Real.norm_of_nonneg he.1).le.trans he.2
    rw [interpolate,indicator_of_notMem h,zero_mul,norm_zero]
    exact zero_le_one
  filter_upwards with p
  by_cases h : X p.1 ∈ A
  · have he : (hit X Y A D b t).indicator (1 : S × S → ℝ) p =
        (belowOn D b).indicator (1 : (J → ℝ) → ℝ) (mix t (Y p.1) (Y p.2)) := by
      by_cases hh' : mix t (Y p.1) (Y p.2) ∈ belowOn D b
      · rw [indicator_of_mem (show p ∈ hit X Y A D b t from ⟨h,hh'⟩),indicator_of_mem hh']
        rfl
      rw [indicator_of_notMem (show p ∉ hit X Y A D b t from fun k => hh' k.2),
        indicator_of_notMem hh']
    simp only [interpolate,indicator_of_mem h,Pi.one_apply,one_mul,he]
    exact smooth_limit D b _
  simp only [interpolate,indicator_of_notMem h,zero_mul,
    indicator_of_notMem (show p ∉ hit X Y A D b t from fun h' => h h'.1)]
  exact tendsto_const_nhds

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossFinite -/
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
local instance bCountPalmCrossFinite : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossFinite : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossFinite : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossFinite : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
variable {X : S → I → ℝ} {Y : S → J → ℝ} {C : I → J → ℝ} {V : J → J → ℝ}

variable {A : Set (I → ℝ)} [Countable J]

theorem finite_comparison (hx : Measurable X) (hy : Measurable Y) (ha : MeasurableSet A)
    (hi : ∀ j, Integrable (fun x => Y x j) P) (hl : IsLowerSet A) (ht : tilts P X Y C V)
    (hc : ∀ i j, C i j ≤ 0) (D : Finset J) (b : J → ℝ) :
    P (X ⁻¹' A ∩ Y ⁻¹' belowOn D b) ≤ P (X ⁻¹' A) * P (Y ⁻¹' belowOn D b) := by
  have h := le_of_tendsto_of_tendsto' (interpolate_limit hx hy ha D b 0)
    (interpolate_limit hx hy ha D b (π/2)) (fun n => smooth_compare hx hy ha hi hl ht hc D n b)
  have h₀ : hit X Y A D b 0 = (X ⁻¹' A ∩ Y ⁻¹' belowOn D b) ×ˢ (univ : Set S) := by
    ext p
    simp [hit,belowOn,mix]
  have h₁ : hit X Y A D b (π/2) = (X ⁻¹' A) ×ˢ (Y ⁻¹' belowOn D b) := by
    ext p
    simp [hit,belowOn,mix]
  rw [h₀,h₁,measureReal_def,measureReal_def,Measure.prod_prod,Measure.prod_prod,
    measure_univ,mul_one] at h
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp h

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossCompare -/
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
local instance bCountPalmCrossCompare : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossCompare : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossCompare : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossCompare : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def down (b : ℕ → ℝ) := {x : ℕ → ℝ | ∀ i, x i ≤ b i}

theorem down_meas (b : ℕ → ℝ) : MeasurableSet (down b) := by
  simp only [down,setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply _) measurable_const

theorem down_lower (b : ℕ → ℝ) : IsLowerSet (down b) :=
  fun _ _ h k i => (h i).trans (k i)

theorem comparison {X : S → I → ℝ} {Y : S → ℕ → ℝ} {C : I → ℕ → ℝ} {V : ℕ → ℕ → ℝ}
    {A : Set (I → ℝ)} (hx : Measurable X) (hy : Measurable Y) (ha : MeasurableSet A)
    (hi : ∀ j, Integrable (fun x => Y x j) P) (hl : IsLowerSet A) (ht : tilts P X Y C V)
    (hc : ∀ i j, C i j ≤ 0) (b : ℕ → ℝ) :
    P (X ⁻¹' A ∩ Y ⁻¹' down b) ≤ P (X ⁻¹' A) * P (Y ⁻¹' down b) := by
  let E := fun n => Y ⁻¹' belowOn (Finset.range n) b
  have hm : Antitone E := fun _ _ h _ h' j hj => h' j (Finset.range_mono h hj)
  have hE : (⋂ n, E n) = Y ⁻¹' down b := by
    ext x
    rw [mem_iInter]
    exact ⟨fun h j => h (j+1) j (Finset.mem_range.mpr (Nat.lt_succ_self j)),fun h _ j _ => h j⟩
  have hlim := tendsto_measure_iInter_atTop (μ := P)
    (fun n => (hy (below_meas (Finset.range n) b)).nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩
  rw [hE] at hlim
  apply ge_of_tendsto (ENNReal.Tendsto.const_mul hlim (Or.inr (measure_ne_top _ _)))
  filter_upwards with n
  refine (measure_mono ?_).trans (finite_comparison hx hy ha hi hl ht hc (Finset.range n) b)
  exact fun x h => ⟨h.1,fun j _ => h.2 j⟩

theorem obs_integrable {z : ℂ} (hz : ‖z‖ < 1) : Integrable (obs z) Pstd := by
  have hh := read_law (v := fun i => mode i z)
    ((mode_covariance hz hz).congr_fun (fun i => sq _)) (obs_hasSum hz)
  have hi : Integrable id (gaussianReal 0 (K z z).toNNReal) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable (by norm_num)
  rw [← hh,integrable_map_measure measurable_id.aestronglyMeasurable (obs_meas z).aemeasurable] at hi
  exact hi

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossDouble -/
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
local instance bCountPalmCrossDouble : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossDouble : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossDouble : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossDouble : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
variable {X : S → I → ℝ} {Y : S → J → ℝ} {C : I → J → ℝ} {V : J → J → ℝ}

theorem double_tilt {Z : S → J → ℝ} {U : J → J → ℝ} (hz : Measurable Z) (hu : tilts P Z Z U U) (hx : Measurable X) (hy : Measurable Y) (ht : tilts P X Y C V)
    (j : J) (a b : ℝ) {H : (I → ℝ) × (J → ℝ) × (J → ℝ) → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ p, HalfPlane.tilt a (V j j) (Y p.1 j) * HalfPlane.tilt b (U j j) (Z p.2 j) *
      H (X p.1,Y p.1,Z p.2) ∂P.prod P) =
    ∫⁻ p, H ((fun i => X p.1 i + a*C i j),(fun k => Y p.1 k + a*V k j),
      fun k => Z p.2 k + b*U k j) ∂P.prod P := by
  have ht' (s : ℝ) : Measurable (fun x => HalfPlane.tilt s (V j j) (Y x j)) := by
    unfold HalfPlane.tilt
    fun_prop
  have hu' : Measurable (fun x => HalfPlane.tilt b (U j j) (Z x j)) := by
    unfold HalfPlane.tilt
    fun_prop
  let F := fun q : (I → ℝ) × (J → ℝ) =>
    ∫⁻ y, H (q.1,q.2,fun k => Z y k + b*U k j) ∂P
  have hf : Measurable F := Measurable.lintegral_prod_right
    (hh.comp (by fun_prop))
  rw [lintegral_prod _ (by
    exact (((ht' a).comp measurable_fst).mul (hu'.comp measurable_snd) |>.mul
      (hh.comp (by fun_prop))).aemeasurable),
    lintegral_prod _ (by exact (hh.comp (by fun_prop)).aemeasurable)]
  refine Eq.trans ?_ (ht j a F hf)
  apply lintegral_congr
  intro x
  simp only [mul_assoc]
  rw [lintegral_const_mul' _ _ (show HalfPlane.tilt a (V j j) (Y x j) ≠ ∞ from ENNReal.ofReal_ne_top)]
  exact congrArg (_ * ·) (hu j b (fun q => H (X x,Y x,q.2)) (hh.comp (by fun_prop)))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
