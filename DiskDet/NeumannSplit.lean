import DiskDet.CircleTrace

/-! # Proposition 2.2 for the weak Sobolev space modulo constants

The hypotheses on a basis are stated entirely in terms of weakly
differentiable functions, the normalized Dirichlet form, and constants.
In particular the series below uses the actual circle mean extended
continuously in the W¹,² norm.
-/
open MeasureTheory Complex Set Metric InnerProductSpace
open scoped RealInnerProductSpace ComplexConjugate ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 750000
noncomputable section
namespace DiskDet.Sobolev.Neumann
open HarmonicMass

open ProbabilityTheory GaussianBasisLaw
open scoped Real

def form (u v : W12) :=
  (2 * π)⁻¹ * ∫ z in D, ⟪u.val.2 z,v.val.2 z⟫_ℝ

theorem form_eq (u v : W12) : form u v = ⟪gradientClass u,gradientClass v⟫_ℝ := by
  rw [← quotient_apply, ← quotient_apply v, quotient_inner]
  rfl

structure WeakBasis where
  e : ℕ → W12
  ortho : ∀ i j, form (e i) (e j) = if i = j then 1 else 0
  total : ∀ u : W12, (∀ i, form (e i) u = 0) → ∃ c : ℝ, u.val.1 = constValue c

theorem weakBasis_nonempty : Nonempty WeakBasis := by
  obtain ⟨b⟩ := exists_countable_basis
  refine ⟨⟨fun i => pinnedPair (b i),?_,?_⟩⟩
  · intro i j
    rw [form_eq,gradientClass_pinned,gradientClass_pinned]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  · intro u hu
    rw [← kernel_iff_constant,LinearMap.mem_ker]
    apply b.repr.injective
    ext i
    simpa only [HilbertBasis.repr_apply_apply,map_zero,lp.coeFn_zero,Pi.zero_apply,
      form_eq,gradientClass_pinned] using hu i

theorem WeakBasis.orthonormal (b : WeakBasis) : Orthonormal ℝ (gradientClass ∘ b.e) := by
  rw [orthonormal_iff_ite]
  intro i j
  exact (form_eq _ _).symm.trans (b.ortho i j)

theorem WeakBasis.complete (b : WeakBasis) :
    (Submodule.span ℝ (range (gradientClass ∘ b.e)))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨u,rfl⟩ := gradientClass_surj x
  change gradientClass u = 0
  rw [← LinearMap.mem_ker,kernel_iff_constant]
  apply b.total
  intro i
  rw [form_eq]
  exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span (mem_range_self i))

def WeakBasis.toHilbert (b : WeakBasis) : HilbertBasis ℕ ℝ Energy :=
  HilbertBasis.mkOfOrthogonalEqBot b.orthonormal b.complete

theorem WeakBasis.basis_eq (b : WeakBasis) :
    ⇑b.toHilbert = gradientClass ∘ b.e := HilbertBasis.coe_mkOfOrthogonalEqBot _ _

def pinnedValue (u : W12) := observe (u.val.1 - constValue (mean u))

theorem pinnedValue_eq (b : WeakBasis) (i : ℕ) :
    pinnedValue (b.e i) = observation (b.toHilbert i) := by
  rw [b.basis_eq,Function.comp_apply,observation_weak]
  rfl

theorem summable_pinned (b : WeakBasis) : Summable (fun i => ‖pinnedValue (b.e i)‖ ^ 2) := by
  simp_rw [pinnedValue_eq]
  exact summable_observation _

def weakLaw (b : WeakBasis) : Measure H0 := seriesLaw (fun i => pinnedValue (b.e i))

theorem weakLaw_eq (b : WeakBasis) : weakLaw b = law b.toHilbert := by
  unfold weakLaw law
  simp_rw [pinnedValue_eq]

theorem weakLaw_independent (b c : WeakBasis) : weakLaw b = weakLaw c := by
  rw [weakLaw_eq,weakLaw_eq,law_independent b.toHilbert c.toHilbert]

/-- The Gaussian decomposition and all finite-dimensional laws of
the pinned harmonic representative, for any weak Dirichlet basis. -/
theorem weak_boundary_split (B : SmoothBasis) (b : WeakBasis) :
    MeasurePreserving (freeBulk B) freeSource (gaussianLaw B.e).toMeasure ∧
    MeasurePreserving (fun s => freeBulk B s + freeHarmonic s)
      freeSource (weakLaw b) ∧
    IndepFun (freeBulk B) freeHarmonic freeSource ∧
    IndepFun (freeBulk B) freeValues freeSource ∧
    (∀ᵐ s ∂freeSource, Represents (freeHarmonic s) (field s.2) ∧
      HarmonicOnNhd (field s.2) D ∧ field s.2 0 = 0) ∧
    (∀ z w : D, covariance (fun s => freeValues s z) (fun s => freeValues s w)
      freeSource = HarmonicKernel.K z w) ∧
    (∀ (n : ℕ) (c : Fin n → ℝ) (z : Fin n → D),
      freeSource.map (fun s => ∑ i, c i * freeValues s (z i)) =
        gaussianReal 0
          (∑ i, ∑ k, c i * c k * HarmonicKernel.K (z i) (z k)).toNNReal) := by
  rw [weakLaw_eq]
  exact free_boundary_split B _

theorem weak_recovery (B : SmoothBasis) (b : WeakBasis) :
    (weakLaw b).map (fun y => (y - extractHarmonic B.e y, extractHarmonic B.e y)) =
      (gaussianLaw B.e).toMeasure.prod ((Loops.coordinateLaw 1).map harmonicDistribution) := by
  rw [weakLaw_eq]
  exact recover_pair B _

end DiskDet.Sobolev.Neumann
