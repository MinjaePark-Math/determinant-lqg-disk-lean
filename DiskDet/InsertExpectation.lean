import DiskDet.InsertedCircle

/-! # Mean length before the disk bias in the first-moment range -/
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

namespace Insert

open Thick Frostman

theorem arc_singular {p : ℝ} (hp : 0 < p) (hp' : p < 1) (y : Boundary) :
    (∫⁻ z, singular p y z ∂arcLaw) ≠ ⊤ := by
  let ok : ℕ → Prop := fun _ => True
  have he (k) : (∫⁻ z, part p y ok k z ∂arcLaw) ≤
      ENNReal.ofReal (Real.exp (0 - (1-p) * scale k)) := by
    rw [part,if_pos (show ok k from trivial),
      lintegral_indicator (show MeasurableSet (cell k y) from measurableSet_ball),setLIntegral_const]
    apply (mul_le_mul_left' (cell_le k y) (price p k)).trans
    rw [price,delta,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    exact le_of_eq (by congr 2; ring)
  apply ne_top_of_le_ne_top _ (lintegral_mono (μ := arcLaw) fun z =>
    singular_bound hp y z ok (l := 0) (fun _ _ => trivial))
  have ht := Measurable.ennreal_tsum (part_meas p y ok)
  rw [lintegral_add_left measurable_const,lintegral_const,lintegral_const_mul _ ht,
    lintegral_tsum (fun k => (part_meas _ _ _ k).aemeasurable)]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top (series (sub_pos.mpr hp') 0) (ENNReal.tsum_le_tsum he))⟩

theorem arc_jac {a : ℝ} (ha : 0 < a) (ht : a^2 < 2) :
    (∫⁻ z, jac a z ∂arcLaw) ≠ ⊤ := by
  have hζ := Complex.isPrimitiveRoot_exp 3 (by decide)
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (↑(3 : ℕ) : ℂ))
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one (by decide)
  let v : Boundary := ⟨ζ,hn⟩
  let w : Boundary := ⟨ζ^2,by rw [norm_pow,hn,one_pow]⟩
  have h := arc_singular (by positivity : 0 < a^2/2) (by linarith)
  apply ne_top_of_le_ne_top _ (lintegral_mono (μ := arcLaw) (jac_dom ha hζ))
  rw [lintegral_add_right _ (singular_meas _ w),lintegral_add_right _ (singular_meas _ v)]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h _,h _⟩,h _⟩

def perimeter (a : ℝ) (C : (ℕ → ℝ) → FiniteMeasure Boundary) (x : ℕ → ℝ) :=
  rawLength a (C x) univ

theorem perimeter_meas (a : ℝ) {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hm : Measurable (fun x => (C x : Measure Boundary))) : Measurable (perimeter a C) :=
  (Measure.measurable_coe MeasurableSet.univ).comp ((raw_meas a).comp hm)

theorem mean_perimeter (a : ℝ) {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (he : (Pstd).bind (fun x => (C x : Measure Boundary)) = arcLaw) :
    (∫⁻ x, perimeter a C x ∂Pstd) = ∫⁻ z, jac a z ∂arcLaw := by
  simp_rw [perimeter,rawLength,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rw [← he,Measure.lintegral_bind hm.aemeasurable (jac_meas a).aemeasurable]

end Insert

end Barrier

end Chart
end DiskDet.Sobolev

