import DiskDet.RadialRecovery

/-! # A jointly Borel version of the recovered harmonic field

Point tests need only be chosen one point at a time. Evaluate them at
finite-valued approximations to the spatial argument and take a limit.
-/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open HarmonicMass HalfPlane
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] prob_std

variable (c : Chart) {ι : Type} [Fintype ι]

open UniformEmbedding

def approx (n : ℕ) : SimpleFunc D D :=
  SimpleFunc.approxOn id measurable_id univ zeroPoint (mem_univ _) n

theorem approx_tendsto (w : D) : Tendsto (fun n => approx n w) atTop (𝓝 w) :=
  SimpleFunc.tendsto_approxOn (f := id) measurable_id (s := univ) (y₀ := zeroPoint)
    (mem_univ _) (x := w) (subset_closure (mem_univ _))

def joint (B : SmoothBasis) (h : H0) (w : D) :=
  limUnder atTop fun n => extractValues B.e h (approx n w)

theorem measurable_joint (B : SmoothBasis) : Measurable (Function.uncurry (joint B)) := by
  change Measurable (fun p : H0 × D => limUnder atTop
    fun n => extractValues B.e p.1 (approx n p.2))
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  apply Measurable.stronglyMeasurable
  classical
  have he : (fun p : H0 × D => extractValues B.e p.1 (approx n p.2)) =
      (fun p => ∑ w ∈ (approx n).range,
        if approx n p.2 = w then extractValues B.e p.1 w else 0) := by
    funext p
    rw [Finset.sum_eq_single_of_mem (approx n p.2) ((approx n).mem_range_self _)]
    · simp
    · intro w _ h
      simp [Ne.symm h]
  rw [he]
  apply Finset.measurable_sum
  intro w _
  exact Measurable.ite (((approx n).measurable.comp measurable_snd) (measurableSet_singleton w)) (((measurable_pointValue w).comp (measurable_extractHarmonic B.e)).comp
    measurable_fst) measurable_const

theorem joint_eq {B : SmoothBasis} {h : H0} (hc : Continuous (extractValues B.e h)) (w : D) :
    joint B h w = extractValues B.e h w :=
  (hc.continuousAt.tendsto.comp (approx_tendsto w)).limUnder_eq

theorem joint_samples (B : SmoothBasis) (p q : ℝ) :
    ∀ᵐ z ∂samples B q, ∀ w : D, joint B (assemble p q z) w =
      q⁻¹ * field z.2.1 w + z.2.2 := by
  unfold samples
  filter_upwards [sample_values B p q,
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae
      harmonic_represents)] with z hv hh w
  have hf : ContinuousOn (field z.2.1) D :=
    fun y hy => (hh.2.1 y hy).1.continuousAt.continuousWithinAt
  have hc : Continuous (extractValues B.e (assemble p q z)) := by
    rw [funext hv]
    exact (continuous_const.mul (continuousOn_iff_continuous_restrict.mp hf)).add continuous_const
  rw [joint_eq hc,hv]

def reading (B : SmoothBasis) (q : ℝ) (h : H0) (w : D) :=
  q * (joint B h w - constantPart B h)

theorem measurable_reading (B : SmoothBasis) (q : ℝ) :
    Measurable (Function.uncurry (reading B q)) :=
  measurable_const.mul ((measurable_joint B).sub ((measurable_constantPart B).comp measurable_fst))

theorem reading_samples (B : SmoothBasis) (p : ℝ) {q : ℝ} (hq : 0 < q) :
    ∀ᵐ z ∂samples B q, ∀ w : D, reading B q (assemble p q z) w = field z.2.1 w := by
  filter_upwards [joint_samples B p q,sample_constant B p q] with z he hu w
  rw [reading,he,hu,add_sub_cancel_right,mul_inv_cancel_left₀ hq.ne']

open scoped Classical in
def radialPoint (r : ℝ) (z : Boundary) : D :=
  if h : (r : ℂ) * z.val ∈ D then ⟨_,h⟩ else zeroPoint

theorem radius {r : ℝ} (hr : 0 < r) (z : Boundary) : ‖(r : ℂ) * z.val‖ = r := by
  rw [norm_mul,z.property,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]

theorem radialPoint_eq {r : ℝ} (hr : 0 < r) (hr' : r < 1) (z : Boundary) :
    (radialPoint r z).val = (r : ℂ) * z.val := by
  have h : (r : ℂ) * z.val ∈ D := mem_ball_zero_iff.mpr ((radius hr z).trans_lt hr')
  simp [radialPoint,h]

def radial (B : SmoothBasis) (q r : ℝ) (h : H0) (z : Boundary) :=
  reading B q h (radialPoint r z)

theorem measurable_radial (B : SmoothBasis) (q : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Measurable (Function.uncurry (radial B q r)) := by
  have hc : Continuous (radialPoint r) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun z => (radialPoint r z).val)
    simp_rw [radialPoint_eq hr hr']
    fun_prop
  let F : H0 × Boundary → H0 × D := fun p => (p.1,radialPoint r p.2)
  have hm : Measurable F := measurable_fst.prodMk (hc.measurable.comp measurable_snd)
  have he : Function.uncurry (radial B q r) = Function.uncurry (reading B q) ∘ F := rfl
  rw [he]
  exact (measurable_reading B q).comp hm

end Chart
end DiskDet.Sobolev

