import DiskDet.ThickDimension
import DiskDet.FrostmanDimension

/-! # The exact full-mass Hausdorff dimension of subcritical circle chaos -/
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

namespace Thick

open PerimeterDimension

theorem upper_fixed {a d : ℝ} (ha : 0 < a) (ha' : a < 2) (hd : 1-a^2/4 < d)
    {C : (ℕ → ℝ) → FiniteMeasure Boundary} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x))) :
    ∀ᵐ x ∂Pstd, fullMassDimension (C x : Measure Boundary) ≤ ENNReal.ofReal d := by
  have ht : Tendsto (fun b : ℝ => 1-b^2/4) (𝓝[<] a) (𝓝 (1-a^2/4)) :=
    (show Continuous (fun b : ℝ => 1-b^2/4) by fun_prop).continuousWithinAt
  have hp : ∀ᶠ b : ℝ in 𝓝[<] a, 0 < b :=
    (lt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  have hleft : ∀ᶠ b : ℝ in 𝓝[<] a, b < a := self_mem_nhdsWithin
  obtain ⟨b,hba,hb,hbd⟩ := (hleft.and
    (hp.and (ht.eventually (gt_mem_nhds hd)))).exists
  have hd' : 0 < d := by nlinarith
  filter_upwards [full ha (show b < a from hba) hs hm hl,carrier_dim hb hd' hbd] with x hx hc
  exact (iInf_le_of_le (carrier b x) (iInf_le_of_le (carrier_meas b x) (iInf_le _ hx)) :
    fullMassDimension (C x : Measure Boundary) ≤ dimH (carrier b x)).trans hc

theorem upper {a : ℝ} (ha : 0 < a) (ha' : a < 2)
    {C : (ℕ → ℝ) → FiniteMeasure Boundary} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x))) :
    ∀ᵐ x ∂Pstd, fullMassDimension (C x : Measure Boundary) ≤ ENNReal.ofReal (1-a^2/4) := by
  have h (q : ℚ) : ∀ᵐ x ∂Pstd, 1-a^2/4 < (q : ℝ) →
      fullMassDimension (C x : Measure Boundary) ≤ ENNReal.ofReal (q : ℝ) := by
    by_cases hq : 1-a^2/4 < (q : ℝ)
    · filter_upwards [upper_fixed ha ha' hq hs hm hl] with x hx _ using hx
    · exact ae_of_all _ fun _ h' => (hq h').elim
  filter_upwards [ae_all_iff.mpr h] with x hx
  by_contra! hlt
  obtain ⟨t,ht,h₁,h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have hp : 0 < t := ENNReal.ofReal_pos.mp ((zero_le _).trans_lt h₁)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ((ENNReal.ofReal_lt_ofReal_iff hp).mp h₁)
  exact h₂.not_ge ((hx q hq).trans (ENNReal.ofReal_le_ofReal hq'.le))

theorem exact_dimension {a : ℝ} (ha : 0 < a) (ha' : a < 2)
    {C : (ℕ → ℝ) → FiniteMeasure Boundary} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x)))
    (hf : ∀ᵐ x ∂Pstd, (C x : Measure Boundary).support = univ) :
    ∀ᵐ x ∂Pstd, fullMassDimension (C x : Measure Boundary) = ENNReal.ofReal (1-a^2/4) := by
  filter_upwards [Frostman.lower ha ha' hs hl hf,upper ha ha' hs hm hl] with x hlo hup
  exact le_antisymm hup hlo

end Thick

end Barrier

end Chart
end DiskDet.Sobolev

