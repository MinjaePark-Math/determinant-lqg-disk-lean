import DiskDet.StripJacobian

/-! Transfer the pinned free-field estimate by reflecting the independent
radial coordinate. This argument uses no estimate of a path supremum. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge CriticalLength
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open scoped BoundedContinuousFunction
namespace Radius
variable {W : Type*} [MeasurableSpace W]

open Semicircle Real
namespace Fixed
variable {a : ℝ} {S T : Type} [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure S} {Q : Measure T}

theorem center_moment :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2),
    2-a ≤ 1/128 → (∫⁻ x, center A ha x ^ (3/4:ℝ) ∂freeSource) ≤ M := by
  obtain ⟨M,hM,hm⟩ := base_moment
  have hf : cap * conventionBound ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨(cap*conventionBound)^(3/4:ℝ)*M,ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf) hM,?_⟩
  intro A a ha hd
  refine (lintegral_mono_ae ((center_upper A ha).mono fun x hx =>
    ENNReal.rpow_le_rpow hx (by norm_num : (0:ℝ) ≤ 3/4))).trans ?_
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3/4)]
  rw [lintegral_const_mul _ ((baseMass_meas A ha).pow_const _)]
  exact mul_le_mul_of_nonneg_left (hm A ha hd) (zero_le _)

def restored (l : Lateral S) (a : ℝ) (R : T × BoundaryPoint → ℝ) (z : S × T) :=
  ∫⁻ u, ENNReal.ofReal (exp (a/2 * R (z.2,u))) ∂l.part 0 z.1

theorem restored_meas (l : Lateral S) (a : ℝ) {R : T × BoundaryPoint → ℝ} (hr : Measurable R) :
    Measurable (restored l a R) := by
  letI := l.sf 0
  have hm : Measurable (fun z : (S × T) × BoundaryPoint =>
      ENNReal.ofReal (exp (a/2 * R (z.1.2,z.2)))) :=
    (measurable_const.mul (hr.comp (measurable_fst.snd.prodMk measurable_snd))).exp.ennreal_ofReal
  exact hm.lintegral_kernel_prod_right' (κ := (l.part 0).comap Prod.fst measurable_fst)

theorem reflect_bound (l : Lateral S) (a : ℝ) {R : T × BoundaryPoint → ℝ} (hr : Measurable R)
    {f : T → T} (hf : ∀ t u, R (f t,u) = -R (t,u)) (z : S × T) :
    l.part 0 z.1 univ ≤ restored l a R z + restored l a R (z.1,f z.2) := by
  have hm : Measurable (fun u => ENNReal.ofReal (exp (a/2 * R (z.2,u)))) :=
    (measurable_const.mul (hr.comp measurable_prodMk_left)).exp.ennreal_ofReal
  rw [restored,restored,← lintegral_add_left hm]
  conv_lhs => rw [← one_mul (l.part 0 z.1 univ),← lintegral_const]
  apply lintegral_mono
  intro u
  dsimp only
  rw [hf,mul_neg]
  rcases le_total 0 (a/2 * R (z.2,u)) with h|h
  · exact le_add_right (ENNReal.one_le_ofReal.mpr (one_le_exp h))
  · exact le_add_left (ENNReal.one_le_ofReal.mpr (one_le_exp (neg_nonneg.mpr h)))

end Fixed
end Radius
end DiskDet.TripleAction.Strip
