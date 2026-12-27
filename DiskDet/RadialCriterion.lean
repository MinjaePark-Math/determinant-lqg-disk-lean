import DiskDet.RadialAction
import DiskDet.RadialLaw

/-! # Necessity in Theorem 1.5, reduced to subcritical radial chaos

All observations and the probability restriction are functions of the
unmarked distribution. In particular there is no independence assumption
between a boundary mark and the harmonic part.
-/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open UniformEmbedding

def change (h : H0) (c : Chart) := c.weyl h

theorem translation_constant (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {r s : ℝ} (hr : 0 < r) (hr' : r < 1) (hs : 1 - r^2 = Real.exp (-s)) (z : Boundary) :
    ∀ᵐ h ∂diskLaw B p q, constantPart B (change h (translate (radialPoint r z))) =
      constantPart B h + radial B q r h z / q - s := by
  let w := radialPoint r z
  have hc : (translate w).centerPoint = w := by
    apply Subtype.ext
    simp [centerPoint,translate_act,diskMap]
  have hk : K (translate w).a (translate w).a = 2*s := by
    have hn : ‖(translate w).a‖ = r := by
      change ‖-(radialPoint r z).val‖ = _
      rw [norm_neg,radialPoint_eq hr hr',radius hr]
    rw [diagonal (translate w).ha,hn,hs,Real.log_exp]
    ring
  filter_upwards [(translate w).constant_change B hp hq] with h he
  rw [hc,hk,mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at he
  exact he

def radialData (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (m : Measure Boundary) [IsProbabilityMeasure m]
    (hc : ∀ a : ℝ, 0 < a → a < 2 → FullSupportChaos (positive B p q) m (radial B q) a) :
    RadialData (diskLaw B p q) q change move where
  qpos := hq
  m := m
  prob_m := inferInstance
  c := constantPart B
  mc := measurable_constantPart B
  k := (mass q)⁻¹
  P := positive B p q
  prob := prob_positive B hp hq
  restr := rfl
  H := radial B q
  meas _ hr hr' := measurable_radial B q hr hr'
  gauss _ _ hr hr' hs := radial_gaussian B hp hq hr hr' hs
  chaos := hc
  rotation u hu := ⟨rotate u hu,rotation_constant B hp hq u hu,rotate_move u hu⟩
  translation r s hr hr' hs z := by
    refine ⟨translate (radialPoint r z),translation_constant B hp hq hr hr' hs z,fun x => ?_⟩
    simpa only [radialPoint_eq hr hr'] using translate_move (radialPoint r z) x

/-- The only analytic hypothesis still required for this implication is
the existence of the stated full-support radial chaos subsequences. -/
theorem marked_charge (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {m : Measure Boundary} [IsProbabilityMeasure m]
    (hc : ∀ a : ℝ, 0 < a → a < 2 → FullSupportChaos (positive B p q) m (radial B q) a)
    (hmark : Marked (diskLaw B p q) change move) : 2 ≤ q :=
  hmark.charge_ge_two (radialData B hp hq m hc)

end Chart
end DiskDet.Sobolev

