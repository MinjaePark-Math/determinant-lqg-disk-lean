import DiskDet.NeumannObservation
import DiskDet.ExpansionMap

/-! # Proposition 2.2 in the Dirichlet completion

The law uses an arbitrary orthonormal basis of the smooth energy
completion modulo constants, pinned by the zero circle average on
the dense family of compact tests and harmonic polynomials.
-/
open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

noncomputable section
namespace DiskDet.Sobolev.Neumann
open HarmonicMass GaussianBasisLaw

theorem read_pinned (B : SmoothBasis) : Pinned (read B) :=
  pinned_of_basis (read B) B (read_bulk B) (read_harmonic B)

theorem read_independent (B C : SmoothBasis) : read B = read C :=
  (read_pinned B).unique (read_pinned C)

/-- The canonical continuous observation. -/
def observation : Energy →L[ℝ] H0 := read has_smooth_basis.some

theorem observation_pinned : Pinned observation := read_pinned _

theorem exists_countable_basis : Nonempty (HilbertBasis ℕ ℝ Energy) := by
  obtain ⟨B⟩ := has_smooth_basis
  let e := (Denumerable.eqv (ℕ ⊕ ℕ)).symm
  have he : Orthonormal ℝ (paired B ∘ e) := (paired_ortho B).comp e e.injective
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot he ?_⟩
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
  exact paired_total B

/-- Independent standard normal coefficients in the specified basis. -/
def law (b : HilbertBasis ℕ ℝ Energy) : Measure H0 :=
  seriesLaw (fun i => observation (b i))

theorem summable_observation (b : HilbertBasis ℕ ℝ Energy) :
    Summable (fun i => ‖observation (b i)‖ ^ 2) :=
  observation_pinned.summable b

theorem law_eq_centered (B : SmoothBasis) (b : HilbertBasis ℕ ℝ Energy) :
    law b = (centeredLaw B 1 1).toMeasure := observation_pinned.law B b

theorem law_independent (b c : HilbertBasis ℕ ℝ Energy) : law b = law c :=
  seriesLaw_eq_of_basis observation b c (summable_observation b)

/-- The Gaussian split, including independence, covariance and pinning,
holds for the law built from any countable Neumann basis. -/
theorem free_boundary_split (B : SmoothBasis) (b : HilbertBasis ℕ ℝ Energy) :
    MeasurePreserving (freeBulk B) freeSource (gaussianLaw B.e).toMeasure ∧
    MeasurePreserving (fun ω => freeBulk B ω + freeHarmonic ω)
      freeSource (law b) ∧
    IndepFun (freeBulk B) freeHarmonic freeSource ∧
    IndepFun (freeBulk B) freeValues freeSource ∧
    (∀ᵐ ω ∂freeSource, Represents (freeHarmonic ω) (field ω.2) ∧
      HarmonicOnNhd (field ω.2) D ∧ field ω.2 0 = 0) ∧
    (∀ z w : D, covariance (fun ω => freeValues ω z) (fun ω => freeValues ω w)
      freeSource = HarmonicKernel.K z w) ∧
    (∀ (n : ℕ) (c : Fin n → ℝ) (z : Fin n → D),
      freeSource.map (fun ω => ∑ i, c i * freeValues ω (z i)) =
        gaussianReal 0
          (∑ i, ∑ k, c i * c k * HarmonicKernel.K (z i) (z k)).toNNReal) := by
  rw [law_eq_centered B b]
  exact free_field_split B

/-- The pair read back on the law itself also has product distribution. -/
theorem recover_pair (B : SmoothBasis) (b : HilbertBasis ℕ ℝ Energy) :
    (law b).map (fun y => (y - extractHarmonic B.e y, extractHarmonic B.e y)) =
      (gaussianLaw B.e).toMeasure.prod ((Loops.coordinateLaw 1).map harmonicDistribution) := by
  rw [law_eq_centered B b]
  exact recovered_product_law B

end DiskDet.Sobolev.Neumann
