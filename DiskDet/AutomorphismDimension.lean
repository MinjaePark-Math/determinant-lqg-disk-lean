import DiskDet.RetainedDisk
import DiskDet.CarrierMeasurability
import DiskDet.ConformalInvariance

/-! # Invariance of the dimension under every holomorphic disk automorphism -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace RadialDimension
open SequenceLaw Gaussian Translation


open PerimeterDimension UniformEmbedding HarmonicKernel
open scoped ComplexConjugate

theorem move_cancel (c : Chart) (x : UniformEmbedding.Boundary) :
    c.inv.move (c.move x) = x := by
  apply Subtype.ext
  change c.inv.inv.act (c.move x) = x.val
  rw [Chart.inv_inv,c.move_cancel]

theorem move_lipschitz (c : Chart) : ∃ K : ℝ≥0, LipschitzWith K c.move := by
  let d := c.inv
  let F := fun p : UniformEmbedding.Boundary × UniformEmbedding.Boundary =>
    d.u * (1 - starRingEnd ℂ d.a * d.a) /
      ((1 - starRingEnd ℂ d.a * p.1.val) * (1 - starRingEnd ℂ d.a * p.2.val))
  have hc : Continuous F := by
    unfold F
    exact continuous_const.div (by fun_prop) (fun p =>
      mul_ne_zero (d.denom p.1.property.le) (d.denom p.2.property.le))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨Real.toNNReal C,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have he : d.act x.val - d.act y.val = F (x,y) * (x.val-y.val) := by
    have hx := d.denom x.property.le
    have hy := d.denom y.property.le
    dsimp only [Chart.act,automorphism,F]
    rw [← mul_sub, div_sub_div _ _ hx hy, ← mul_div_assoc, div_mul_eq_mul_div]
    congr 1
    ring
  change dist (d.act x.val) (d.act y.val) ≤ _ * dist x.val y.val
  rw [dist_eq_norm,he,norm_mul,dist_eq_norm]
  exact mul_le_mul_of_nonneg_right ((hC (x,y) (mem_univ _)).trans (Real.le_coe_toNNReal C))
    (norm_nonneg _)

def motion (c : Chart) : UniformEmbedding.Boundary ≃ᵐ UniformEmbedding.Boundary where
  toFun := c.move
  invFun := c.inv.move
  left_inv := move_cancel c
  right_inv := by
    intro x
    simpa only [Chart.inv_inv] using move_cancel c.inv x
  measurable_toFun := (move_lipschitz c).choose_spec.continuous.measurable
  measurable_invFun := (move_lipschitz c.inv).choose_spec.continuous.measurable

theorem chart_dimension (c : Chart) (μ : Measure UniformEmbedding.Boundary) :
    fullMassDimension (μ.map c.move) = fullMassDimension μ :=
  dimension_map_biLipschitz μ (motion c) (move_lipschitz c).choose_spec
    (move_lipschitz c.inv).choose_spec

theorem automorphism_dimension {ψ χ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ D)
    (hχ : DifferentiableOn ℂ χ D) (mψ : MapsTo ψ D D) (mχ : MapsTo χ D D)
    (hl : LeftInvOn χ ψ D) (hr : LeftInvOn ψ χ D) :
    ∃ c : Chart, EqOn ψ c.act D ∧ EqOn χ c.inv.act D ∧
      ∀ μ : Measure UniformEmbedding.Boundary,
        fullMassDimension (μ.map c.move) = fullMassDimension μ := by
  obtain ⟨c,h,k⟩ := Chart.classify hψ hχ mψ mχ hl hr
  exact ⟨c,h,k,chart_dimension c⟩

end RadialDimension

end DiskDet.Sobolev.Change

