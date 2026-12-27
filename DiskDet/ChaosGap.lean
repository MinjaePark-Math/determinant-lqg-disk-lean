import DiskDet.EnergyJensen
import DiskDet.TrimProbability

/-! # Lower tails for the total radial chaos mass at every small scale -/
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

namespace LowerTail

open Frostman

open DiskDet.GaussianDistance DiskDet.SequenceLaw

def threshold (k : ℕ) := ENNReal.ofReal (1/2) * ex (-(k:ℝ))

def small (a : ℝ) (n k : ℕ) := regular ∩ {x | massAt a n x < threshold k}

theorem small_meas (a : ℝ) (n k : ℕ) : MeasurableSet (small a n k) :=
  regular_meas.inter (measurableSet_lt (meas_massAt _ _) measurable_const)

def slopeRate (a d : ℝ) (l : ℕ) := 1 + a/2 * energyRate d (1/2) l

theorem slopeRate_pos {a : ℝ} (ha : 0 < a) (d : ℝ) (l : ℕ) : 0 < slopeRate a d l := by
  unfold slopeRate energyRate
  positivity

theorem gap {a b d : ℝ} (ha : 0 < a) (hd : 0 < d) {l n : ℕ} (hl : l ≤ n)
    (k m : ℕ) (u : ℕ → ℝ) (x y : Fin m → ℝ)
    (hx : joinBlocks (x,u) ∈ retains a b d (1/2) l n)
    (hy : joinBlocks (y,u) ∈ small a n k) :
    (k:ℝ) / slopeRate a d l ≤ dist (pack y) (pack x) := by
  let μ := (trim a b d l n (joinBlocks (x,u)) : Measure Boundary)
  have hm := trim_lower hx
  have hc := center_bound a b hd (by norm_num : (0:ℝ) < 1/2) hl _ hm
  have he := energy_Jensen (by norm_num : (0:ℝ) < 1/2) ha n μ hm hc (move x y)
  have hp : massAt a n (joinBlocks (y,u)) < threshold k := hy.2
  rw [mass_change a n x y u hx.1 hy.1] at hp
  by_contra! h
  have hv := (lt_div_iff₀ (slopeRate_pos ha d l)).mp h
  unfold slopeRate at hv
  apply hp.not_ge
  refine le_trans ?_ (he.trans (lintegral_mono' (trim_le _ _ _ _ _ _) le_rfl))
  apply mul_le_mul_left'
  apply ex_mono
  rw [norm_move]
  nlinarith [dist_nonneg (x := pack y) (y := pack x)]

theorem radial_tail {a r : ℝ} (ha : 0 < a) (ha' : a < 2) (hr : 0 < r) :
    ∃ (l : ℕ) (H : ℝ≥0∞), H ≠ ⊤ ∧ ∀ n ≥ l, ∀ k,
      Pstd (small a n k) ≤ H * ex (-r * k) := by
  obtain ⟨b,hab,hb⟩ := choose_barrier ha ha'
  obtain ⟨d,hd,hd'⟩ := exists_between (sub_pos.mpr hb)
  obtain ⟨l,p,hp,hp'⟩ := retained_prob ha hab hd hd'
  have hfin := ((hp' l le_rfl).trans_lt (measure_lt_top _ _)).ne
  let L := slopeRate a d l
  have hL : 0 < L := slopeRate_pos ha d l
  let c := (r*L*len)^2/2
  refine ⟨l,p⁻¹ * ex c,ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hp.ne')
    ENNReal.ofReal_ne_top,fun n hn k => ?_⟩
  have h := separation (retains_meas a b d (1/2) l n) (small_meas a n k)
    (mul_pos hr hL).le (fun m u x y => gap ha hd hn k (2*m) u x y)
  have he : (r*L*len)^2/2 - r*L*((k:ℝ)/slopeRate a d l) = c + -r*k := by
    change c - r*L*((k:ℝ)/L) = _
    field_simp
    ring
  rw [he,ex_add] at h
  rw [mul_assoc,← ENNReal.mul_le_iff_le_inv hp.ne' hfin]
  exact (mul_le_mul' (hp' n hn) le_rfl).trans h

end LowerTail

end Barrier

end Chart
end DiskDet.Sobolev


