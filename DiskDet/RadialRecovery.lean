import DiskDet.ChartInvariance
import DiskDet.UniformEmbeddingTheorem

/-! # Reading the scalar and harmonic field under the infinite disk law

On one event in the bulk Gaussian space the recovery works for all
weakly harmonic backgrounds. This permits the integrated constant to be
retained without replacing its infinite measure by a probability.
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

open TwoCharge

def zeroPoint : D := ⟨0,mem_ball_self (by norm_num)⟩

def constantPart (B : SmoothBasis) (w : H0) := extractValues B.e w zeroPoint

theorem measurable_constantPart (B : SmoothBasis) : Measurable (constantPart B) :=
  (measurable_pointValue zeroPoint).comp (measurable_extractHarmonic B.e)

def good (B : SmoothBasis) (p : ℝ) (g : H0) :=
  ∀ h : H0, WeakHarmonic h → extractHarmonic B.e (p⁻¹ • g + h) = h

theorem good_ae (B : SmoothBasis) (p : ℝ) : ∀ᵐ g ∂(gaussianLaw B.e).toMeasure, good B p g := by
  have hz : WeakHarmonic 0 := fun t => map_zero _
  have h := (projection_recovery B.e B.ortho p⁻¹ (H := fun _ => 0)
    (MeasurePreserving.id (gaussianLaw B.e).toMeasure) (ae_of_all _ fun _ => hz)).2.2.2.2
  filter_upwards [h] with g hg k hk
  simp only [id_eq,add_zero,extractHarmonic,sub_eq_zero] at hg
  have e : coords B.e (p⁻¹ • g + k) = coords B.e (p⁻¹ • g) := by
    funext i
    change coefficient (B.e i) (p⁻¹ • g + k) = coefficient (B.e i) (p⁻¹ • g)
    rw [map_add,(weakHarmonic_iff k).mp hk,add_zero]
  rw [extractHarmonic,e,← hg,add_sub_cancel_left]

theorem affine_represents {h : H0} {f : ℂ → ℝ} (hr : Represents h f)
    (hc : ContinuousOn f D) (a u : ℝ) :
    Represents (a • h + u • oneImage) (fun z => a * f z + u) := by
  intro t
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hr t,oneImage,read_plane,
    ← integral_const_mul,← integral_const_mul,← integral_add
      ((test_integrable hc t).const_mul a)
      ((test_integrable (continuousOn_const (c := (1 : ℝ))) t).const_mul u)]
  apply setIntegral_congr_fun measurableSet_ball
  intro z _
  dsimp only
  ring

theorem good.eval {B : SmoothBasis} {p : ℝ} {g h : H0} (hg : good B p g)
    (hh : WeakHarmonic h) {f : ℂ → ℝ} (hr : Represents h f) (hc : ContinuousOn f D)
    (q u : ℝ) (z : D) :
    extractValues B.e (p⁻¹ • g + (q⁻¹ • h + u • oneImage)) z = q⁻¹ * f z + u := by
  rw [extractValues,hg _ ((hh.smul _).add (weakHarmonic_one.smul _))]
  exact pointValue_eq (affine_represents hr hc q⁻¹ u)
    ((continuousOn_const.mul hc).add continuousOn_const) z

theorem corrected_weak (q : ℝ) : ∀ᵐ x ∂Pstd, WeakHarmonic (c.corrected q x) := by
  have hac : Pstd ≪ c.tilted q := by
    have hm : Measurable (HalfPlane.tilt q (K c.a c.a) ∘ c.scalar) := by
      have := c.measurable_scalar
      unfold HalfPlane.tilt
      fun_prop
    apply withDensity_absolutelyContinuous' hm.aemeasurable
    exact ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  apply hac.ae_le
  apply (ae_map_iff (p := WeakHarmonic) (c.measurable_corrected q).aemeasurable
    isClosed_weakHarmonic.measurableSet).mp
  rw [c.corrected_law]
  exact (ae_map_iff measurable_harmonicDistribution.aemeasurable
    isClosed_weakHarmonic.measurableSet).mpr (harmonic_represents.mono
      fun _ h => h.1.weakHarmonic h.2.1)

abbrev SampleSpace := H0 × (ℕ → ℝ) × ℝ

def samples (B : SmoothBasis) (q : ℝ) :=
  (gaussianLaw B.e).toMeasure.prod ((Pstd).prod (constantLaw q))

def assemble (p q : ℝ) (z : SampleSpace) := p⁻¹ • z.1 + harmonicConstant q z.2

theorem measurable_assemble (p q : ℝ) : Measurable (assemble p q) :=
  (measurable_const.smul measurable_fst).add ((measurable_harmonicConstant q).comp measurable_snd)

theorem assemble_law (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    MeasurePreserving (assemble p q) (samples B q) (diskLaw B p q) := by
  refine ⟨measurable_assemble p q,?_⟩
  have h := Measure.map_prod_map (gaussianLaw B.e).toMeasure ((Pstd).prod (constantLaw q))
    measurable_id (measurable_harmonicConstant q)
  rw [Measure.map_id] at h
  rw [disk_decomposition B hp hq,harmonicLaw,h,Measure.map_map (measurable_attachBulk p)
    (measurable_id.prodMap (measurable_harmonicConstant q))]
  rfl

theorem sample_values (B : SmoothBasis) (p q : ℝ) :
    ∀ᵐ z ∂samples B q, ∀ w : D, extractValues B.e (assemble p q z) w =
      q⁻¹ * field z.2.1 w + z.2.2 := by
  unfold samples
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (good_ae B p),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae
      harmonic_represents)] with z hg h w
  exact hg.eval (h.1.weakHarmonic h.2.1) h.1
    (fun y hy => (h.2.1 y hy).1.continuousAt.continuousWithinAt) q z.2.2 w

theorem sample_constant (B : SmoothBasis) (p q : ℝ) :
    ∀ᵐ z ∂samples B q, constantPart B (assemble p q z) = z.2.2 := by
  filter_upwards [sample_values B p q] with z h
  rw [constantPart,h,zeroPoint]
  simp [field_zero]

end Chart
end DiskDet.Sobolev

