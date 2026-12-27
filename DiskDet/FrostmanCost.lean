import DiskDet.FrostmanPrice

/-! # Vanishing expected loss for the mass distribution bound -/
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

def cost (a b d : ℝ) (l n : ℕ) (x : ℕ → ℝ) :=
  (massAt a n x - total a b l n x) + ∑' j, charge a b d (j+l) n x

theorem cost_meas (a b d : ℝ) (l n : ℕ) : Measurable (cost a b d l n) :=
  ((meas_massAt a n).sub (total_meas a b l n)).add (Measurable.ennreal_tsum fun j => charge_meas a b d (j+l) n)

theorem cost_mean {a b d : ℝ} (ha : 0 < a) (hab : a < b) (l n : ℕ) :
    (∫⁻ x, cost a b d l n x ∂Pstd) ≤ lossTail a b l + budget a b d l := by
  have ht := lintegral_mono (μ := Pstd) (total_le a b l n)
  rw [mean_massAt] at ht
  unfold cost
  rw [lintegral_add_right _ (Measurable.ennreal_tsum fun j => charge_meas a b d (j+l) n),
    lintegral_tsum (fun j => (charge_meas a b d (j+l) n).aemeasurable)]
  refine add_le_add ?_ (ENNReal.tsum_le_tsum fun j => charge_mean ha b d (j+l) n)
  rw [lintegral_sub (total_meas _ _ _ _) (ne_of_lt (ht.trans_lt ENNReal.one_lt_top))
    (ae_of_all _ (total_le a b l n)),mean_massAt,tsub_le_iff_right,add_comm]
  exact total_mean ha hab l n

theorem cost_zero {a b d : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d) (hb : d < 1 - rate a b)
    (s : ℕ → ℕ) :
    ∀ᵐ x ∂Pstd, liminf (fun l => liminf (fun i => cost a b d l (s i) x) atTop) atTop = 0 := by
  have hm (l) : Measurable (fun x => liminf (fun i => cost a b d l (s i) x) atTop) :=
    Measurable.liminf (fun i => cost_meas a b d l (s i))
  have he (l) : (∫⁻ x, liminf (fun i => cost a b d l (s i) x) atTop ∂Pstd) ≤
      lossTail a b l + budget a b d l := by
    apply (lintegral_liminf_le (fun i => cost_meas a b d l (s i))).trans
    have ht : (fun i => ∫⁻ x, cost a b d l (s i) x ∂Pstd) ≤ᶠ[atTop]
        (fun _ => lossTail a b l + budget a b d l) :=
      Eventually.of_forall fun i => cost_mean ha hab l (s i)
    simpa using liminf_le_liminf ht
  have hz := (loss_zero hab).add (budget_zero hd hb)
  rw [add_zero] at hz
  have hv := (lintegral_liminf_le (μ := Pstd) hm).trans
    ((liminf_le_liminf (Eventually.of_forall he)).trans hz.liminf_eq.le)
  exact (lintegral_eq_zero_iff (Measurable.liminf hm)).mp (le_antisymm hv (zero_le _))


end Frostman

end Barrier

end Chart
end DiskDet.Sobolev

