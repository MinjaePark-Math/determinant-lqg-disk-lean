import DiskDet.PalmJoinLogTail

/-! ## PalmJoinUniformK -/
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
local instance bCountPalmJoinUniformK : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinUniformK : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinUniformK : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinUniformK : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem partial_error (n i j : ℕ) (w z : B) :
    ‖z.val-w.val‖ * |K (pt i w) (pt j z) - partialK n (pt i w) (pt j z)| ≤
      8 * ((n:ℝ)+1)⁻¹ := by
  let x := pt i w * conj (pt j z)
  have hx : ‖x‖ < 1 := by
    rw [show x = pt i w * conj (pt j z) from rfl,norm_mul,Complex.norm_conj]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (pt_lt _ _) (pt_lt _ _).le
  have hc : ‖z.val-w.val‖ / 2 ≤ ‖1-x‖ := by
    unfold x pt
    rw [chord]
    exact chord_bound (mul_nonneg (r_nonneg i) (r_nonneg j)) _ _
  have he : K (pt i w) (pt j z) - partialK n (pt i w) (pt j z) =
      2 * (-Complex.log (1-x) - abelPartial x n).re := by
    rw [partial_eq,K,Complex.sub_re,Complex.neg_re,Complex.log_re]
    unfold x
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hu := mul_le_mul hc (Complex.abs_re_le_norm (-Complex.log (1-x) - abelPartial x n))
    (abs_nonneg _) (norm_nonneg _)
  linarith [abel_log hx n]

theorem partial_uniform {w z : B} (hne : w ≠ z) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : ℕ,
      |K (pt i w) (pt j z) - partialK n (pt i w) (pt j z)| ≤ ε := by
  have hp : 0 < ‖z.val-w.val‖ := norm_sub_pos_iff.mpr (mt Subtype.ext hne.symm)
  obtain ⟨N,hN⟩ := exists_nat_ge (8 / (‖z.val-w.val‖ * ε))
  filter_upwards [eventually_ge_atTop N] with n hn i j
  apply le_of_mul_le_mul_left _ hp
  refine (partial_error n i j w z).trans ?_
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm _ ((n:ℝ)+1)]
  exact (div_le_iff₀ (by positivity : 0 < ‖z.val-w.val‖ * ε)).mp
    (hN.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinForm -/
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
local instance bCountPalmJoinForm : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinForm : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinForm : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinForm : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

structure RayForm where
  coeff : ℕ → ℝ
  val : Ω → ℝ
  meas : Measurable val
  series : ∀ᵐ x ∂Pstd, HasSum (fun j => x j * coeff j) (val x)

def RayForm.pairs (X Y : RayForm) (c : ℝ) :=
  HasSum (fun j => X.coeff j * Y.coeff j) c

theorem RayForm.symm {X Y : RayForm} {c : ℝ} (h : X.pairs Y c) : Y.pairs X c :=
  HasSum.congr_fun h fun _ => mul_comm _ _

theorem forms_variance [Fintype J] (X : J → RayForm) (V : J → J → ℝ)
    (hv : ∀ i j, (X i).pairs (X j) (V i j)) (c : J → ℝ) :
    HasSum (fun k => (∑ i, c i * (X i).coeff k)^2)
      (∑ i, ∑ j, c i*c j*V i j) := by
  have hs : HasSum
      (fun k => ∑ i, ∑ j, c i*c j*((X i).coeff k * (X j).coeff k))
      (∑ i, ∑ j, c i*c j*V i j) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => HasSum.mul_left _ (hv i j)
  refine hs.congr_fun fun k => ?_
  rw [sq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem forms_gaussian [Fintype J] (X : J → RayForm) (V : J → J → ℝ)
    (hv : ∀ i j, (X i).pairs (X j) (V i j)) (c : J → ℝ) :
    (Pstd).map (fun x => ∑ i, c i * (X i).val x) =
      gaussianReal 0 (∑ i, ∑ j, c i*c j*V i j).toNNReal := by
  refine read_law (forms_variance X V hv c) ?_
  filter_upwards [ae_all_iff.mpr (fun i => (X i).series)] with x hx
  have hs : HasSum (fun j => ∑ i, c i * (x j * (X i).coeff j))
      (∑ i, c i * (X i).val x) :=
    hasSum_sum fun i _ => (hx i).mul_left _
  refine hs.congr_fun fun j => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinGaussian -/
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
local instance bCountPalmJoinGaussian : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinGaussian : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinGaussian : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinGaussian : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem forms_pair [Fintype I] (X : I → RayForm) (Y : RayForm) (V : I → I → ℝ)
    (d : I → ℝ) (W : ℝ) (hv : ∀ i j, (X i).pairs (X j) (V i j))
    (hd : ∀ i, (X i).pairs Y (d i)) (hw : Y.pairs Y W) :
    HalfPlane.GaussianPair Pstd (fun x i => (X i).val x) Y.val (fun i => -d i) W := by
  classical
  intro L
  let e := fun i : I => fun k : I => if i = k then (1 : ℝ) else 0
  let b := fun i => L (e i)
  have he (v : I → ℝ) : L v = ∑ i, b i * v i := by
    have hh : ∑ i, v i • e i = v := by
      funext k
      simp [Finset.sum_apply,e,mul_ite]
    have hs := congrArg L hh
    rw [map_sum] at hs
    simpa only [b,map_smul,smul_eq_mul,mul_comm] using hs.symm
  refine ⟨∑ i, ∑ j, b i*b j*V i j,?_⟩
  intro t s
  let c : I ⊕ Unit → ℝ := Sum.elim (fun i => t*b i) (fun _ => s)
  let p : I ⊕ Unit → RayForm := Sum.elim X (fun _ => Y)
  let U : I ⊕ Unit → I ⊕ Unit → ℝ :=
    Sum.elim (fun i => Sum.elim (V i) (fun _ => d i)) (fun _ => Sum.elim d (fun _ => W))
  have hp : ∀ i j, (p i).pairs (p j) (U i j) := by
    rintro (i|_) (j|_)
    · exact hv _ _
    · exact hd _
    · exact RayForm.symm (hd _)
    · exact hw
  let v := ∑ i, ∑ j, c i*c j*U i j
  have hn : 0 ≤ v := ge_of_tendsto (forms_variance p U hp c).tendsto_sum_nat
    (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨v.toNNReal,?_,?_⟩
  · refine Eq.trans (Measure.map_congr ?_) (forms_gaussian p U hp c)
    filter_upwards with x
    simp only [he,c,p,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
      Finset.mul_sum,← mul_assoc]
  rw [Real.coe_toNNReal _ hn,he]
  simp only [v,c,U,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
    Finset.sum_add_distrib,Finset.mul_sum]
  have h₁ : ∑ i, ∑ j, t*b i*(t*b j)*V i j = ∑ i, ∑ j, t^2*(b i*b j*V i j) := by
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h₁]
  have h₂ (i : I) : t*b i*s*d i + s*(t*b i)*d i = -(2*t*s*(b i * -d i)) := by ring
  have h₃ := Finset.sum_congr (rfl : (Finset.univ : Finset I) = _) (fun i _ => h₂ i)
  rw [Finset.sum_add_distrib,Finset.sum_neg_distrib] at h₃
  linear_combination h₃

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinRead -/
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
local instance bCountPalmJoinRead : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinRead : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinRead : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinRead : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

variable (X : J → RayForm) (V : J → J → ℝ) (hv : ∀ i j, (X i).pairs (X j) (V i j))

include hv in
theorem form_cancel (j : J) (s : ℝ) :
    ((Pstd).withDensity (HalfPlane.tilt s (V j j) ∘ (X j).val)).map
      (fun x i => (X i).val x - s*V i j) =
    (Pstd).map (fun x i => (X i).val x) := by
  let M := (Pstd).map (fun x i => (X i).val x)
  let πs := fun A : Finset J => M.map (A.restrict («π» := fun _ => ℝ))
  refine IsProjectiveLimit.unique (P := πs) ?_ (show IsProjectiveLimit M πs from fun _ => rfl)
  intro A
  have hA : Measurable (A.restrict («π» := fun _ => ℝ)) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  unfold πs M
  rw [Measure.map_map hA (measurable_pi_lambda _ fun i => (X i).meas.sub measurable_const),
    Measure.map_map hA (measurable_pi_lambda _ fun i => (X i).meas)]
  have hh := forms_pair (fun i : A => X i) (X j) (fun i k : A => V i k)
    (fun i => V i j) (V j j) (fun i k => hv i k) (fun i => hv i j) (hv j j)
  have he := HalfPlane.cancel_shift hh (measurable_pi_lambda _ fun i => (X i).meas) (X j).meas s
  simp only [Pi.add_def,Pi.smul_def,smul_eq_mul,mul_neg,← sub_eq_add_neg] at he
  exact he

include hv in
theorem form_tilt (j : J) (s : ℝ) {F : (J → ℝ) → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, HalfPlane.tilt s (V j j) ((X j).val x) * F (fun i => (X i).val x) ∂Pstd) =
      ∫⁻ x, F (fun i => (X i).val x + s*V i j) ∂Pstd := by
  let g := fun y : J → ℝ => F (fun i => y i + s*V i j)
  have hg : Measurable g := hf.comp (measurable_pi_lambda _ fun _ =>
    (measurable_pi_apply _).add measurable_const)
  have hm : Measurable (HalfPlane.tilt s (V j j) ∘ (X j).val) := by
    have h := (X j).meas
    unfold HalfPlane.tilt
    fun_prop
  have h := congrArg (fun μ => ∫⁻ y, g y ∂μ) (form_cancel X V hv j s)
  dsimp only at h
  rw [lintegral_map hg (measurable_pi_lambda _ fun i => (X i).meas.sub measurable_const),
    lintegral_map hg (measurable_pi_lambda _ fun i => (X i).meas),
    lintegral_withDensity_eq_lintegral_mul _ hm
      (g := fun x => g (fun i => (X i).val x - s*V i j))
      (hg.comp (measurable_pi_lambda _ fun i => (X i).meas.sub measurable_const))] at h
  simpa only [g,Function.comp_apply,Pi.mul_apply,sub_add_cancel] using h

def fromForms (h : ∀ i j, (X i).pairs (X j) (V i j)) : Ensemble Pstd J where
  val := fun x i => (X i).val x
  cov := V
  meas := measurable_pi_lambda _ fun i => (X i).meas
  integ := by
    intro j
    have hh := read_law (v := (X j).coeff)
      (HasSum.congr_fun (h j j) (fun i => sq _)) (X j).series
    have hi : Integrable id (gaussianReal 0 (V j j).toNNReal) :=
      (memLp_id_gaussianReal' 2 (by norm_num)).integrable (by norm_num)
    rw [← hh,integrable_map_measure measurable_id.aestronglyMeasurable (X j).meas.aemeasurable] at hi
    exact hi
  tilt := by
    intro j s H hH
    exact form_tilt X V h j s (hH.comp (measurable_id.prodMk measurable_id))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinModes -/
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
local instance bCountPalmJoinModes : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinModes : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinModes : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinModes : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def fullForm (z : ℂ) (hz : ‖z‖ < 1) : RayForm where
  coeff j := mode j z
  val := obs z
  meas := obs_meas _
  series := obs_hasSum hz

def lowForm (n : ℕ) (z : ℂ) : RayForm where
  coeff := mask (Finset.range (2*n)) (fun j => mode j z)
  val := modeSum (Finset.range (2*n)) (fun j => mode j z)
  meas := modeSum_meas _ _
  series := ae_of_all _ fun _ => mask_observe _ _ _

def RayForm.diff (X Y : RayForm) : RayForm where
  coeff j := X.coeff j - Y.coeff j
  val x := X.val x - Y.val x
  meas := X.meas.sub Y.meas
  series := by
    filter_upwards [X.series,Y.series] with x hx hy
    simp only [mul_sub]
    exact hx.sub hy

def highForm (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) := (fullForm z hz).diff (lowForm n z)

def nilForm : RayForm where
  coeff _ := 0
  val _ := 0
  meas := measurable_const
  series := by simp; exact hasSum_zero

theorem nil_pairs (X : RayForm) : nilForm.pairs X 0 := by
  simp [RayForm.pairs,nilForm]
  exact hasSum_zero

theorem full_pairs {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    (fullForm z hz).pairs (fullForm w hw) (K z w) :=
  mode_covariance hz hw

theorem low_pairs (n : ℕ) (z w : ℂ) : (lowForm n z).pairs (lowForm n w) (partialK n z w) := by
  have h : HasSum (fun j => if j ∈ Finset.range (2*n) then mode j z * mode j w else 0)
      (partialK n z w) := by
    let F := fun j => if j ∈ Finset.range (2*n) then mode j z * mode j w else 0
    have he : partialK n z w = ∑ j ∈ Finset.range (2*n), F j :=
      Finset.sum_congr rfl fun _ hj => (if_pos hj).symm
    rw [he]
    exact hasSum_sum_of_ne_finset_zero (f := F) (fun j hj => if_neg hj)
  exact h.congr_fun fun j => by
    by_cases h : j < 2*n <;> simp [lowForm,mask,h]

theorem full_low (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (w : ℂ) :
    (fullForm z hz).pairs (lowForm n w) (partialK n z w) := by
  exact HasSum.congr_fun (low_pairs n z w) fun j => by
    by_cases h : j < 2*n <;> simp [lowForm,fullForm,mask,h]

theorem partial_symm (n : ℕ) (z w : ℂ) : partialK n z w = partialK n w z := by
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem low_full (n : ℕ) (z : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    (lowForm n z).pairs (fullForm w hw) (partialK n z w) := by
  rw [partial_symm]
  exact RayForm.symm (full_low n hw z)

theorem high_pairs (n : ℕ) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    (highForm n z hz).pairs (highForm n w hw) (K z w - partialK n z w) := by
  have hh := HasSum.sub (full_pairs hz hw) (low_pairs n z w)
  exact hh.congr_fun fun j => by
    by_cases h : j < 2*n <;>
      simp [highForm,RayForm.diff,fullForm,lowForm,mask,h]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinShared -/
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
local instance bCountPalmJoinShared : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinShared : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinShared : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinShared : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def locate (w z : B) (i : Twig) := pt (i.1+1) (if i.2 then z else w)

theorem locate_lt (w z : B) (i : Twig) : ‖locate w z i‖ < 1 := pt_lt _ _

def shareForm (n : ℕ) (w z : B) (i : Twig) : RayForm :=
  if i.2 then lowForm n (locate w z i) else fullForm _ (locate_lt w z i)

def privateRay (n : ℕ) (w z : B) (i : Twig) : RayForm :=
  if i.2 then highForm n _ (locate_lt w z i) else nilForm

def sharedCov (n : ℕ) (w z : B) (i j : Twig) :=
  if i.2 || j.2 then partialK n (locate w z i) (locate w z j)
  else K (locate w z i) (locate w z j)

def privateCov (n : ℕ) (w z : B) (i j : Twig) :=
  if i.2 && j.2 then K (locate w z i) (locate w z j) - partialK n (locate w z i) (locate w z j)
  else 0

theorem shared_pairs (n : ℕ) (w z : B) (i j : Twig) :
    (shareForm n w z i).pairs (shareForm n w z j) (sharedCov n w z i j) := by
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩
  · exact full_pairs (locate_lt w z (i,false)) (locate_lt w z (j,false))
  · exact full_low n (locate_lt w z (i,false)) (locate w z (j,true))
  · exact low_full n (locate w z (i,true)) (locate_lt w z (j,false))
  · exact low_pairs n (locate w z (i,true)) (locate w z (j,true))

theorem private_pairs (n : ℕ) (w z : B) (i j : Twig) :
    (privateRay n w z i).pairs (privateRay n w z j) (privateCov n w z i j) := by
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩
  · exact nil_pairs _
  · exact nil_pairs _
  · exact RayForm.symm (nil_pairs _)
  · exact high_pairs n (locate_lt w z (i,true)) (locate_lt w z (j,true))

def joined (n : ℕ) (w z : B) : Ensemble pairedLaw Twig :=
  (fromForms _ _ (shared_pairs n w z)).add (fromForms _ _ (private_pairs n w z))

theorem joined_cov (n : ℕ) (w z : B) (i j : Twig) :
    (joined n w z).cov i j =
      if i.2 = j.2 then (pairRay w z).cov i j else partialK n (locate w z i) (locate w z j) := by
  change sharedCov n w z i j + privateCov n w z i j =
    if i.2 = j.2 then K (locate w z i) (locate w z j) else _
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩ <;>
    simp [sharedCov,privateCov]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinOrderK -/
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
local instance bCountPalmJoinOrderK : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinOrderK : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinOrderK : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinOrderK : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem joined_order {w z : B} (hne : w ≠ z) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, crossOrder (joined n w z) (pairRay w z) ε ∧
      crossOrder (pairRay w z) (joined n w z) ε := by
  filter_upwards [partial_uniform hne he,partial_uniform hne.symm he] with n hn hn'
  have hh (i j : Twig) (hij : i.2 ≠ j.2) :
      |(pairRay w z).cov i j - (joined n w z).cov i j| ≤ ε := by
    rw [joined_cov,if_neg hij]
    rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩ <;> try exact (hij rfl).elim
    · exact hn (i+1) (j+1)
    exact hn' (i+1) (j+1)
  have hs (i j : Twig) (h : i.2 = j.2) : (joined n w z).cov i j = (pairRay w z).cov i j := by
    rw [joined_cov,if_pos h]
  refine ⟨⟨hs,?_⟩,fun i j h => (hs i j h).symm,?_⟩
  · intro i j h
    linarith [(abs_le.mp (hh i j h)).1]
  intro i j h
  linarith [(abs_le.mp (hh i j h)).2]

theorem exact_variance {r : ℝ} (hr : 0 < r) : ∃ v : ℂ, ‖v‖ < 1 ∧ K v v = r := by
  let t := exp (-r/2)
  have ht : t < 1 := exp_lt_one_iff.mpr (by linarith)
  have hp : 0 < t := exp_pos _
  let v : ℂ := ↑(√(1-t))
  have he : ‖v‖ = √(1-t) := by
    unfold v
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  have hv : ‖v‖ < 1 := by
    rw [he]
    nlinarith [sq_sqrt (by linarith : 0 ≤ 1-t)]
  refine ⟨v,hv,?_⟩
  rw [HarmonicKernel.diagonal hv,he,sq_sqrt (by linarith),sub_sub_cancel]
  unfold t
  rw [log_exp]
  ring
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinFinite -/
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
local instance bCountPalmJoinFinite : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinFinite : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinFinite : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinFinite : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def finiteOff (w z : B) (a : ℕ → ℝ) (L : ℝ) :=
  ∀ᶠ n : ℕ in atTop, CauchySeq (orthSeq (joined n w z) w z a L)

theorem approximable_of_finite {w z : B} (hne : w ≠ z) {a : ℕ → ℝ} {L : ℝ}
    (h : finiteOff w z a L) : approximablePair w z a L := by
  intro δ hd
  have hp : 0 < δ^4 := by positivity
  obtain ⟨v,hv,he⟩ := exact_variance hp
  obtain ⟨n,⟨hf,hg⟩,hc⟩ := ((joined_order hne hp).and h).exists
  exact ⟨v,joined n w z,hv,he.le,he.symm ▸ hf,he.symm ▸ hg,hc⟩

theorem off_of_finite (m : ℕ) {a : ℕ → ℝ} (hb : ∀ i, a i < 2)
    (ht : Tendsto a atTop (𝓝 2))
    (h : ∀ᵐ p ∂mCircle.prod mCircle, p.1 ≠ p.2 → finiteOff p.1 p.2 a m) :
    offLimit m a := by
  apply off_approx m hb ht
  filter_upwards [h] with p hp hn
  exact approximable_of_finite hn (hp hn)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinSplit -/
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
local instance bCountPalmJoinSplit : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinSplit : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinSplit : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinSplit : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def invertSide (i : Twig) : Twig := (i.1,!i.2)

def splitLaw := (Pstd).prod pairedLaw
instance split_prob : IsProbabilityMeasure splitLaw := by unfold splitLaw; infer_instance

def splitRay (n : ℕ) (w z : B) : Ensemble splitLaw Twig :=
  (fromForms (fun i => lowForm n (locate w z i)) (fun i j => partialK n (locate w z i) (locate w z j)) (fun _ _ => low_pairs n _ _)).add
    ((fromForms (fun i => privateRay n z w (invertSide i))
      (fun i j => privateCov n z w (invertSide i) (invertSide j))
      (fun _ _ => private_pairs n z w _ _)).add
      (fromForms _ _ (private_pairs n w z)))

theorem split_ray_cov (n : ℕ) (w z : B) (i j : Twig) :
    (splitRay n w z).cov i j = (joined n w z).cov i j := by
  rw [joined_cov]
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩ <;>
    simp [splitRay,fromForms,Ensemble.add,pairRay,samples,locate,privateCov,invertSide]

theorem split_orth (n : ℕ) (w z : B) (b : Twig → ℝ) (L : ℝ) :
    orthProb (joined n w z) b L = orthProb (splitRay n w z) b L := by
  have h := split_ray_cov n w z
  unfold orthProb
  exact le_antisymm
    (orthant_order _ _ (fun i j => (h i j).ge) (fun i => h i i) _)
    (orthant_order _ _ (fun i j => (h i j).le) (fun i => (h i i).symm) _)

def wingPath (n : ℕ) (w : B) (u x : Ω) (i : ℕ) :=
  (lowForm n (pt (i+1) w)).val u + (highForm n _ (pt_lt (i+1) w)).val x

theorem split_ray_val (n : ℕ) (w z : B) (u x y : Ω) (i : ℕ) (r : Bool) :
    (splitRay n w z).val (u,x,y) (i,r) =
      if r then wingPath n z u y i else wingPath n w u x i := by
  cases r <;> simp [splitRay,fromForms,Ensemble.add,privateRay,invertSide,nilForm,wingPath,locate]
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinWings -/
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
local instance bCountPalmJoinWings : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinWings : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinWings : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinWings : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def wingSet (n : ℕ) (w z : B) (a b L : ℝ) (u : Ω) : Set Ω :=
  {x | ∀ i, wingPath n w u x i ≤ pairWall w z a b (i,false) + L}

def wing (n : ℕ) (w z : B) (a b L : ℝ) (u : Ω) :=
  (criticalScale a:ℝ≥0∞) * Pstd (wingSet n w z a b L u)

theorem wing_meas (n : ℕ) (w z : B) (a b L : ℝ) : Measurable (wing n w z a b L) := by
  let E : Set (Ω × Ω) :=
    {p | ∀ i, wingPath n w p.1 p.2 i ≤ pairWall w z a b (i,false) + L}
  have hm : MeasurableSet E := by
    simp only [E,setOf_forall]
    refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
    exact ((lowForm n (pt (i+1) w)).meas.comp measurable_fst).add
      ((highForm n _ (pt_lt (i+1) w)).meas.comp measurable_snd)
  exact measurable_const.mul (measurable_measure_prodMk_left hm)

theorem split_section (n : ℕ) (w z : B) (a b L : ℝ) (u : Ω) :
    Prod.mk u ⁻¹' ((splitRay n w z).val ⁻¹' orthant (fun i => pairWall w z a b i + L)) =
      wingSet n w z a b L u ×ˢ wingSet n z w b a L u := by
  have hv (i : ℕ) : pairWall w z a b (i,true) = pairWall z w b a (i,false) := by
    simp [pairWall]
    ring
  ext ⟨x,y⟩
  change (∀ i, (splitRay n w z).val (u,x,y) i ≤ pairWall w z a b i + L) ↔
    x ∈ wingSet n w z a b L u ∧ y ∈ wingSet n z w b a L u
  constructor
  · intro h
    exact ⟨fun i => by simpa only [split_ray_val,Bool.false_eq_true,↓reduceIte] using h (i,false),
      fun i => by simpa only [split_ray_val,hv,↓reduceIte] using h (i,true)⟩
  rintro ⟨hx,hy⟩ ⟨i,_|_⟩
  · rw [split_ray_val]
    exact hx i
  rw [split_ray_val,hv]
  exact hy i

theorem wing_product (n : ℕ) (w z : B) (a b L : ℝ) :
    weightedOrth (joined n w z) w z a b L =
      ∫⁻ u, wing n w z a b L u * wing n z w b a L u ∂Pstd := by
  rw [weightedOrth,split_orth,orthProb]
  unfold splitLaw
  rw [Measure.prod_apply ((splitRay n w z).meas (orthant_meas _)),
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_congr fun u => ?_
  rw [split_section,pairedLaw,Measure.prod_prod,wing,wing,mul_mul_mul_comm]
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinBudget -/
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
local instance bCountPalmJoinBudget : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinBudget : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinBudget : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinBudget : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def budget (n : ℕ) (u : Ω) := ∑ j ∈ Finset.range (2*n), |u j| * √2

theorem budget_nonneg (n : ℕ) (u : Ω) : 0 ≤ budget n u :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem budget_meas (n : ℕ) : Measurable (budget n) := by unfold budget; fun_prop

theorem budget_band (n : ℕ) : ∃ q : ℕ, Pstd {x | budget n x ≤ (q:ℝ)} ≠ 0 := by
  by_contra! he
  have h : (⋃ q : ℕ, {x | budget n x ≤ (q:ℝ)}) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (exists_nat_ge (budget n x))
  have hh := measure_iUnion_null he
  rw [h,measure_univ] at hh
  exact one_ne_zero hh

theorem low_budget (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (u : Ω) :
    |(lowForm n z).val u| ≤ budget n u := by
  change |∑ j ∈ Finset.range (2*n), u j * mode j z| ≤ ∑ j ∈ Finset.range (2*n), |u j| * √2
  refine (Finset.abs_sum_le_sum_abs (fun j => u j * mode j z) (Finset.range (2*n))).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul,mode,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hs : Real.sqrt (2 / ((j / 2 + 1 : ℕ) : ℝ)) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (div_le_self (by norm_num) (by simp))
  have hp : ‖z ^ (j/2+1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz.le
  refine le_trans (mul_le_mul hs ?_ (abs_nonneg _) (Real.sqrt_nonneg _)) (mul_one _).le
  split
  · exact (Complex.abs_re_le_norm _).trans hp
  exact (Complex.abs_im_le_norm _).trans hp

theorem wing_move (n : ℕ) (w z : B) (a b L : ℝ) (u v : Ω) {q : ℝ} (hq : budget n v ≤ q) :
    wing n w z a b L u ≤ wing n w z a b (L+budget n u+q) v := by
  refine mul_le_mul_of_nonneg_left (measure_mono ?_) (zero_le _)
  intro x hx i
  have h := hx i
  unfold wingPath at h ⊢
  linarith [(abs_le.mp (low_budget n (pt_lt (i+1) w) u)).1,
    (abs_le.mp (low_budget n (pt_lt (i+1) w) v)).2]
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinIntegrable -/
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
local instance bCountPalmJoinIntegrable : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinIntegrable : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinIntegrable : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinIntegrable : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem coord_exp (j : ℕ) (c : ℝ) : Integrable (fun u : Ω => exp (c * u j)) Pstd := by
  have h : (Pstd).map (fun u : Ω => u j) = gaussianReal 0 1 :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) j).map_eq
  refine mgf_pos_iff.mp (show 0 < mgf (fun u : Ω => u j) Pstd c from ?_)
  rw [mgf_gaussianReal h]
  exact exp_pos _

theorem coord_abs_exp (j : ℕ) (c : ℝ) :
    Integrable (fun u : Ω => exp (c * |u j|)) Pstd := by
  apply ((coord_exp j c).add (coord_exp j (-c))).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  refine ae_of_all _ fun u => ?_
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  rcases le_total 0 (u j) with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos h,mul_neg,← neg_mul]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem coord_sum_exp (s : Finset ℕ) (c : ℝ) :
    Integrable (fun u : Ω => exp (c * ∑ j ∈ s, |u j|)) Pstd := by
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert j s hj ih =>
    apply ((coord_abs_exp j (2*c)).add (ih (2*c))).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    refine ae_of_all _ fun u => ?_
    simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_pos (exp_pos _),Finset.sum_insert hj]
    rcases le_total (c * |u j|) (c * ∑ k ∈ s, |u k|) with h|h
    · exact (exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_left (exp_pos _).le)
    exact (exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_right (exp_pos _).le)

theorem budget_exp (n : ℕ) (c : ℝ) :
    Integrable (fun u => exp (c * budget n u)) Pstd := by
  simpa only [budget,← Finset.sum_mul,mul_assoc,mul_left_comm,mul_comm] using
    coord_sum_exp (Finset.range (2*n)) (c * √2)
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinDom -/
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
local instance bCountPalmJoinDom : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinDom : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinDom : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinDom : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem wing_shift_bound (n : ℕ) (w z : B) (a b L : ℝ) (u : Ω) (q : ℕ) :
    wing n w z a b L u * wing n z w b a L u * Pstd {x | budget n x ≤ (q:ℝ)} ≤
      weightedOrth (joined n w z) w z a b (L + budget n u + q) := by
  rw [wing_product,← setLIntegral_const]
  refine le_trans ?_ (setLIntegral_le_lintegral {x | budget n x ≤ (q:ℝ)} _)
  refine setLIntegral_mono' (measurableSet_le (budget_meas n) measurable_const) ?_
  intro v hv
  exact mul_le_mul' (wing_move n w z a b L u v hv) (wing_move n z w b a L u v hv)

theorem wing_majorant (n : ℕ) (w z : B) {C : ℝ≥0∞} (hc : C ≠ ∞)
    (h : envelopeAt (joined n w z) w z C) (L : ℝ) :
    ∃ G : Ω → ℝ≥0∞, (∫⁻ x, G x ∂Pstd) ≠ ∞ ∧
      ∀ {a b : ℝ}, smallCharges a b → ∀ u, wing n w z a b L u * wing n z w b a L u ≤ G u := by
  obtain ⟨q,hq⟩ := budget_band n
  let d := Pstd {x | budget n x ≤ (q:ℝ)}
  let A := C * ENNReal.ofReal (exp (8*(max 0 L+q))) / d
  have hA : A ≠ ∞ := ENNReal.div_ne_top (by finiteness) hq
  refine ⟨fun u => A * ENNReal.ofReal (exp (8*budget n u)),?_,?_⟩
  · rw [lintegral_const_mul' _ _ hA]
    have hi := budget_exp n 8
    exact ENNReal.mul_ne_top hA ((lintegral_ofReal_ne_top_iff_integrable hi.1
      (ae_of_all _ fun _ => (exp_pos _).le)).mpr hi)
  intro a b hab u
  dsimp only [A]
  rw [div_eq_mul_inv,mul_right_comm _ (_⁻¹),← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl hq) (Or.inl (measure_ne_top _ _))]
  refine (wing_shift_bound n w z a b L u q).trans ((h hab _).trans ?_)
  rw [mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
  have hx : max 0 (L+budget n u+q) ≤ max 0 L+q+budget n u :=
    max_le (by have := budget_nonneg n u; positivity) (by linarith [le_max_right (0:ℝ) L])
  linarith
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
