import DiskDet.BarrierMass
import DiskDet.FourierCriterion

/-! # Full support without a separate nontriviality assumption -/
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

variable {a : ℝ} {s : ℕ → ℕ} {C : (ℕ → ℝ) → FiniteMeasure Boundary}

theorem weak_limit_mass (ha : 0 < a) (ha' : a < 2) (hs : Tendsto s atTop atTop)
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x))) :
    (∫⁻ x, (C x : Measure Boundary) univ ∂Pstd) = 1 := by
  apply mass_mean ha ha' hs
  filter_upwards [hl] with x hx
  have h := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hx (1 : Boundary →ᵇ ℝ≥0)
  simpa [massAt] using h

theorem weak_limit_pos (ha : 0 < a) (ha' : a < 2) (hs : Tendsto s atTop atTop)
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x))) :
    0 < (Pstd) {x | (C x : Measure Boundary) univ ≠ 0} := by
  by_contra! h
  have hz : ∀ᵐ x ∂Pstd, (C x : Measure Boundary) univ = 0 :=
    ae_iff.mpr (le_antisymm h (zero_le _))
  have he := weak_limit_mass ha ha' hs hl
  rw [lintegral_congr_ae (g := fun _ => 0) hz,lintegral_zero] at he
  exact zero_ne_one he

theorem weak_limit_support (ha : 0 < a) (ha' : a < 2) (hs : Tendsto s atTop atTop)
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x))) :
    ∀ᵐ x ∂Pstd, (C x : Measure Boundary).support = univ := by
  have hr (i) : 0 < R (s i) ∧ R (s i) < 1 := ⟨Rpos _,Rlt _⟩
  have ho := fourier_support (a := a) (r := fun i => R (s i)) hr arc_rotation hm hl
    (weak_limit_pos ha ha' hs hl)
  filter_upwards [ho] with x hx
  letI := hx
  exact Measure.support_eq_univ

theorem R_top : Tendsto R atTop (𝓝 1) := by
  have ht : Tendsto (fun n => -scale n) atTop atBot := by
    refine Filter.tendsto_atBot.mpr fun b => ?_
    filter_upwards [Filter.tendsto_atTop.mp scale_top (-b)] with n hn
    linarith
  have h := Real.tendsto_exp_atBot.comp ht
  simpa only [Function.comp_def,sub_zero,Real.sqrt_one] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub h).sqrt

theorem nonzero_of_weak_limit (ha : 0 < a) (ha' : a < 2) (hs : Tendsto s atTop atTop)
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x))) :
    NonzeroLimit a :=
  ⟨R ∘ s,fun _ => ⟨Rpos _,Rlt _⟩,C,R_top.comp hs,hm,hl,weak_limit_pos ha ha' hs hl⟩

end Barrier

end Chart
end DiskDet.Sobolev

