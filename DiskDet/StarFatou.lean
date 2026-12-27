import DiskDet.StarSoft
import DiskDet.StarUniform

/-! # Uniform integer moment bounds at the actual radial limit -/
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

open UniformEmbedding ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Barrier

namespace Star

theorem mass_eq (a : ℝ) (k n : ℕ) (x : ℕ → ℝ) :
    mass a k n x = softened a k (approx a n x) := by
  have hw : Measurable (fun z => ENNReal.ofReal (W a n x z)) :=
    (continuous_density a (Rpos n) (Rlt n) x).measurable.ennreal_ofReal
  change _ = ∫⁻ z, soft a k z ∂arcLaw.withDensity (fun z => ENNReal.ofReal (W a n x z))
  rw [lintegral_withDensity_eq_lintegral_mul _ hw (soft_meas a k)]
  apply lintegral_congr
  intro z
  simp only [Pi.mul_apply,Weq,Y,soft,E_add]
  rw [show a^2/4 * scale n = a^2 * scale n/4 by ring]
  rfl

theorem fatou_power {f : ℕ → (ℕ → ℝ) → ℝ≥0∞} {g : (ℕ → ℝ) → ℝ≥0∞}
    (h : ∀ᵐ x ∂Pstd, Tendsto (fun i => f i x) atTop (𝓝 (g x)))
    (hm : ∀ i, Measurable (f i)) {m : ℕ} {B : ℝ≥0∞}
    (hb : ∀ i, (∫⁻ x, f i x ^ m ∂Pstd) ≤ B) :
    (∫⁻ x, g x ^ m ∂Pstd) ≤ B := by
  have hmeas (i) : Measurable (fun x => f i x ^ m) :=
    (ENNReal.continuous_pow m).measurable.comp (hm i)
  have hf := lintegral_liminf_le (μ := Pstd) hmeas
  have he : (fun i => ∫⁻ x, f i x ^ m ∂Pstd) ≤ᶠ[atTop] (fun _ => B) :=
    Eventually.of_forall hb
  apply le_trans _ (hf.trans ((liminf_le_liminf he).trans_eq (liminf_const B)))
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  exact (((ENNReal.continuous_pow m).tendsto _).comp hx).liminf_eq.ge

theorem power_bound {a : ℝ} (ha : 0 < a) (ha' : a < 2) (m : ℕ)
    {s : ℕ → ℕ} {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hs : Tendsto s atTop atTop)
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x))) :
    (∫⁻ x, Insert.perimeter a C x ^ m ∂Pstd) ≤ bound a m := by
  have hfin := Insert.finite_raw (Complex.isPrimitiveRoot_exp 3 (by decide)) ha ha' hs hm hl
  apply fatou_power (f := fun k x => softened a k (C x)) _
    (fun k => (Measure.measurable_lintegral (soft_meas a k)).comp hm)
  · intro k
    apply fatou_power (f := fun i => mass a k (s i)) _
      (fun i => mass_meas a k (s i)) (fun i => uniform ha m k (s i))
    filter_upwards [hl] with x hx
    simp_rw [mass_eq]
    exact soft_weak hx a k
  · filter_upwards [hfin,no_atoms_of_weak_limit ha ha' hs hl] with x hx hna
    exact soften_limit a (C x) hx

end Star

end Barrier

end Chart
end DiskDet.Sobolev

