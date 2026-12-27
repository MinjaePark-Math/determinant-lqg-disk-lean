import DiskDet.ChartInvariance
import DiskDet.DiskSchwarz

/-! # Conformal invariance of the two-charge measure (Proposition 2.3)

This statement uses arbitrary mutually inverse holomorphic maps ψ and χ
of the open disk. Equality on compact tests defines the Weyl action,
so values of either map outside the disk play no role.
-/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

/-- The change of charts in the paper, tested against every compact
smooth function. The transformed test is uniquely specified inside D
and vanishes outside by compact support. -/
def IsWeyl (ψ χ : ℂ → ℂ) (T : H0 → H0) : Prop :=
  ∀ t : Test, ∃ s : Test, (∀ z ∈ D, s.val z = ‖deriv χ z‖ ^ 2 * t.val (χ z)) ∧
    ∀ h, readTest t (T h) = readTest s h + ∫ z in D, Real.log ‖deriv ψ z‖ * t.val z

theorem IsWeyl.unique {ψ χ : ℂ → ℂ} {T U : H0 → H0} (ht : IsWeyl ψ χ T)
    (hu : IsWeyl ψ χ U) : T = U := by
  funext h
  apply Chart.eq_by_tests
  intro t
  obtain ⟨s,hs,hT⟩ := ht t
  obtain ⟨r,hr,hU⟩ := hu t
  have e : s = r := by
    apply Subtype.ext
    funext z
    by_cases hz : z ∈ D
    · rw [hs z hz,hr z hz]
    · rw [image_eq_zero_of_notMem_tsupport (fun k => hz (inside s k)),
        image_eq_zero_of_notMem_tsupport (fun k => hz (inside r k))]
  rw [hT,hU,e]

theorem Chart.isWeyl (c : Chart) {ψ χ : ℂ → ℂ}
    (e : EqOn ψ c.act D) (d : EqOn χ c.inv.act D) : IsWeyl ψ χ c.weyl := by
  intro t
  refine ⟨c.pushTest t,?_,?_⟩
  · intro z hz
    have h : χ =ᶠ[𝓝 z] c.inv.act := (isOpen_ball.eventually_mem hz).mono fun _ h => d h
    rw [c.push_eq t hz,h.deriv_eq,h.eq_of_nhds]
  · intro h
    rw [c.read_weyl]
    congr 1
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    have he : ψ =ᶠ[𝓝 z] c.act := (isOpen_ball.eventually_mem hz).mono fun _ h => e h
    dsimp only
    rw [he.deriv_eq]

/-- The Weyl change exists and preserves the original, unnormalized
measure for every pair of positive charges and every smooth basis. -/
theorem conformal_invariance {ψ χ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ D) (hχ : DifferentiableOn ℂ χ D)
    (mψ : MapsTo ψ D D) (mχ : MapsTo χ D D)
    (hl : LeftInvOn χ ψ D) (hr : LeftInvOn ψ χ D) :
    ∃ T, IsWeyl ψ χ T ∧ ∀ (B : SmoothBasis) (p q : ℝ), 0 < p → 0 < q →
      MeasurePreserving T (diskLaw B p q) (diskLaw B p q) := by
  obtain ⟨c,e,d⟩ := Chart.classify hψ hχ mψ mχ hl hr
  exact ⟨c.weyl,c.isWeyl e d,fun B _ _ hp hq => c.invariant B hp hq⟩

theorem IsWeyl.preserves {ψ χ : ℂ → ℂ} {T : H0 → H0} (h : IsWeyl ψ χ T)
    (hψ : DifferentiableOn ℂ ψ D) (hχ : DifferentiableOn ℂ χ D)
    (mψ : MapsTo ψ D D) (mχ : MapsTo χ D D)
    (hl : LeftInvOn χ ψ D) (hr : LeftInvOn ψ χ D)
    (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    MeasurePreserving T (diskLaw B p q) (diskLaw B p q) := by
  obtain ⟨U,hu,hU⟩ := conformal_invariance hψ hχ mψ mχ hl hr
  rw [h.unique hu]
  exact hU B p q hp hq

end DiskDet.Sobolev

