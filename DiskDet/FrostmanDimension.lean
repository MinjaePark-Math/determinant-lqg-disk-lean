import DiskDet.FrostmanLimit
import DiskDet.FrostmanDiameter

/-! # The mass distribution principle for the subcritical circle measure -/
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

namespace Frostman

open PerimeterDimension

theorem dimension {d : ℝ} (hd : 0 < d) {l : ℕ} {μ ν : Measure Boundary}
    [NoAtoms μ] (hv : ν ≤ μ) (hp : 0 < ν univ)
    (hb : ∀ k ≥ l, ∀ z : Boundary, ν (ball z (delta k / 2)) ≤ (price d k)⁻¹) :
    ENNReal.ofReal d ≤ fullMassDimension μ := by
  have hf : factor d ≠ ⊤ :=
    ne_of_lt (ENNReal.rpow_lt_top_of_nonneg hd.le ENNReal.ofReal_ne_top)
  have hf' : factor d ≠ 0 := by
    rw [factor,ENNReal.ofReal_rpow_of_nonneg (by positivity) hd.le]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let ρ := (factor d)⁻¹ • ν
  have hm := Measure.le_hausdorffMeasure d ρ (ENNReal.ofReal (delta l/4))
    (ENNReal.ofReal_pos.mpr (by have := delta_pos l; positivity)) (by
      intro S hS
      unfold ρ
      rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_le_iff hf' hf]
      exact diameter_bound hd.le hv hb S hS)
  refine le_iInf fun S => le_iInf fun hS => le_iInf fun hμ => ?_
  have hν : ν Sᶜ = 0 := hv.absolutelyContinuous hμ
  have hs : 0 < ν S := by
    rwa [← measure_add_measure_compl hS,hν,add_zero] at hp
  have ht : 0 < ρ S := by
    unfold ρ
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hf) hs.ne'
  rw [ENNReal.ofReal_eq_coe_nnreal hd.le]
  exact le_dimH_of_hausdorffMeasure_ne_zero
    (ht.trans_le (Measure.le_iff'.mp hm S)).ne'

theorem lower_fixed {a d : ℝ} (ha : 0 < a) (ha' : a < 2)
    (hd : 0 < d) (had : d < 1 - a^2/4)
    {C : (ℕ → ℝ) → FiniteMeasure Boundary} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x)))
    (hf : ∀ᵐ x ∂Pstd, (C x : Measure Boundary).support = univ) :
    ∀ᵐ x ∂Pstd, ENNReal.ofReal d ≤ fullMassDimension (C x : Measure Boundary) := by
  obtain ⟨b,hab,hb⟩ := choose ha' had
  filter_upwards [hl,hf,no_atoms_of_weak_limit ha ha' hs hl,cost_zero ha hab hd hb s]
    with x hlim hfull hna hc
  let z : Boundary := ⟨1,norm_one⟩
  have hz : z ∈ (C x : Measure Boundary).support := by simp [hfull]
  have hp := (Measure.mem_support_iff_forall z).mp hz univ univ_mem
  obtain ⟨ν,l,hv,hp',hb'⟩ := survives hs hlim hp hc
  exact dimension hd hv hp' hb'

theorem lower {a : ℝ} (ha : 0 < a) (ha' : a < 2)
    {C : (ℕ → ℝ) → FiniteMeasure Boundary} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x)))
    (hf : ∀ᵐ x ∂Pstd, (C x : Measure Boundary).support = univ) :
    ∀ᵐ x ∂Pstd, ENNReal.ofReal (1-a^2/4) ≤ fullMassDimension (C x : Measure Boundary) := by
  have h (q : ℚ) : ∀ᵐ x ∂Pstd, 0 < (q : ℝ) → (q : ℝ) < 1-a^2/4 →
      ENNReal.ofReal (q : ℝ) ≤ fullMassDimension (C x : Measure Boundary) := by
    by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) < 1-a^2/4
    · filter_upwards [lower_fixed ha ha' hq.1 hq.2 hs hl hf] with x hx _ _ using hx
    · exact ae_of_all _ fun _ h₁ h₂ => (hq ⟨h₁,h₂⟩).elim
  filter_upwards [ae_all_iff.mpr h] with x hx
  by_contra! hlt
  obtain ⟨t,ht,h₁,h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have hp : 0 < 1-a^2/4 := by nlinarith
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ((ENNReal.ofReal_lt_ofReal_iff hp).mp h₂)
  exact h₁.not_ge ((ENNReal.ofReal_le_ofReal hq.le).trans (hx q (ht.trans_lt hq) hq'))

end Frostman

end Barrier

end Chart
end DiskDet.Sobolev

