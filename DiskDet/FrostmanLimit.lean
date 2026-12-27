import DiskDet.FrostmanTrim
import DiskDet.FrostmanCompact

/-! # A positive submeasure in the weak limit -/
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

theorem survives {a b d : ℝ} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {x : ℕ → ℝ} {M : FiniteMeasure Boundary}
    (hm : Tendsto (fun i => approx a (s i) x) atTop (𝓝 M))
    (hp : 0 < (M : Measure Boundary) univ)
    (hc : liminf (fun l => liminf (fun i => cost a b d l (s i) x) atTop) atTop = 0) :
    ∃ (ν : Measure Boundary) (l : ℕ), ν ≤ M ∧ 0 < ν univ ∧
      ∀ k ≥ l, ∀ z : Boundary, ν (ball z (delta k / 2)) ≤ (price d k)⁻¹ := by
  let m := (M : Measure Boundary) univ
  have hfin : m ≠ ⊤ := measure_ne_top _ _
  have hpos := ENNReal.toReal_pos hp.ne' hfin
  let t := ENNReal.ofReal (m.toReal/3)
  have ht : 0 < t := ENNReal.ofReal_pos.mpr (by positivity)
  have hlt : t+t < m := by
    unfold t
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin]
    linarith
  obtain ⟨l,hl⟩ := (frequently_lt_of_liminf_lt (h := hc.trans_lt ht)).exists
  have hfr := (frequently_lt_of_liminf_lt (h := hl)).and_eventually
    ((mass_limit hm).eventually (lt_mem_nhds hlt))
  choose r hr hcost hmass using frequently_atTop.mp hfr
  have hr' : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_id
  let μ (i : ℕ) := approx a (s (r i)) x
  let ν (i : ℕ) := trim a b d l (s (r i)) x
  have hμ : Tendsto μ atTop (𝓝 M) := hm.comp hr'
  have hle (i) : (ν i : Measure Boundary) ≤ μ i := trim_le _ _ _ _ _ _
  obtain ⟨p,N,hs',hn⟩ := extract hμ hle
  refine ⟨N,l,dominated (hμ.comp hs'.tendsto_atTop) hn (fun i => hle (p i)),?_,?_⟩
  · apply ht.trans_le
    apply ge_of_tendsto (mass_limit hn)
    refine Eventually.of_forall fun i => ?_
    by_contra! h
    exact (hmass (p i)).not_ge ((trim_cost a b d l (s (r (p i))) x).trans
      (add_le_add h.le (hcost (p i)).le))
  · intro k hk z
    apply (open_lower hn isOpen_ball).trans
    have htop := hs.comp (hr'.comp hs'.tendsto_atTop)
    have hv : (fun i => ((ν ∘ p) i : Measure Boundary) (ball z (delta k/2))) ≤ᶠ[atTop]
        (fun _ => (price d k)⁻¹) :=
      (Filter.tendsto_atTop.mp htop k).mono fun i hi => trim_ball a b d hk hi x z
    simpa using liminf_le_liminf hv

end Frostman

end Barrier

end Chart
end DiskDet.Sobolev

