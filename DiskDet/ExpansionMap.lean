import DiskDet.NeumannBasis

/-! # The map from the Neumann energy space into the observed field space

The squared norms of the prescribed images of the basis are summable.
Cauchy–Schwarz therefore constructs the map by absolutely convergent
series and bounds its operator norm.
-/

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

noncomputable section
namespace DiskDet.Sobolev.Neumann

section Synthesis

variable {ι E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (b : HilbertBasis ι ℝ E) (v : ι → F) (hv : Summable (fun i => ‖v i‖ ^ 2))

private def lengths (hv : Summable (fun i => ‖v i‖ ^ 2)) : lp (fun _ : ι => ℝ) 2 :=
  ⟨fun i => ‖v i‖, memℓp_gen (by simpa using hv)⟩

private theorem two_conjugate :
    (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
  simpa using Real.HolderConjugate.two_two

include hv in
private theorem synthesis_sum (x : E) : Summable (fun i => ‖b.repr x i • v i‖) := by
  have h := lp.summable_mul two_conjugate (b.repr x) (lengths v hv)
  change Summable (fun i => ‖b.repr x i‖ * ‖‖v i‖‖) at h
  simpa only [norm_smul, norm_norm] using h

variable [CompleteSpace F]

private def synthesis : E →L[ℝ] F := by
  let A : E →ₗ[ℝ] F := {
    toFun := fun x => ∑' i, b.repr x i • v i
    map_add' := by
      intro x y
      simp only [map_add, lp.coeFn_add, Pi.add_apply, add_smul]
      exact (synthesis_sum b v hv x).of_norm.tsum_add (synthesis_sum b v hv y).of_norm
    map_smul' := by
      intro c x
      simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_assoc]
      exact (synthesis_sum b v hv x).of_norm.tsum_const_smul c
  }
  refine A.mkContinuous ‖lengths v hv‖ fun x => ?_
  refine (norm_tsum_le_tsum_norm (synthesis_sum b v hv x)).trans ?_
  have h := lp.tsum_mul_le_mul_norm' two_conjugate (lengths v hv) (b.repr x)
  change ∑' i, ‖‖v i‖‖ * ‖b.repr x i‖ ≤ ‖lengths v hv‖ * ‖b.repr x‖ at h
  simpa only [norm_smul, norm_norm, LinearIsometryEquiv.norm_map, mul_comm] using h

private theorem synthesis_basis (i : ι) : synthesis b v hv (b i) = v i := by
  classical
  change (∑' j, b.repr (b i) j • v j) = v i
  rw [b.repr_self, tsum_eq_single i]
  · simp [lp.single_apply]
  · intro j hj
    simp [lp.single_apply, hj]

end Synthesis

private def imageOf (B : SmoothBasis) : ℕ ⊕ ℕ → H0 := Sum.elim (bulk B.e) harmonicImage

private theorem imageOf_summable (B : SmoothBasis) :
    Summable (fun i => ‖imageOf B i‖ ^ 2) :=
  Summable.sum _ (bulk_summable _ B.ortho) harmonic_summable

/-- The continuous observation map for the Neumann basis. -/
def read (B : SmoothBasis) : Energy →L[ℝ] H0 :=
  synthesis (basis B) (imageOf B) (imageOf_summable B)

theorem read_bulk (B : SmoothBasis) (i : ℕ) :
    read B (basis B (.inl i)) = bulk B.e i :=
  synthesis_basis (basis B) (imageOf B) (imageOf_summable B) (.inl i)

theorem read_harmonic (B : SmoothBasis) (j : ℕ) :
    read B (basis B (.inr j)) = harmonicImage j :=
  synthesis_basis (basis B) (imageOf B) (imageOf_summable B) (.inr j)

theorem read_summable (B : SmoothBasis) :
    Summable (fun i => ‖read B (basis B i)‖ ^ 2) := by
  apply Summable.sum
  · simpa only [Function.comp_def, read_bulk] using bulk_summable B.e B.ortho
  · simpa only [Function.comp_def, read_harmonic] using harmonic_summable

/-- Synthesis into an arbitrary complete target with square-summable basis images. -/
theorem exists_synthesis {ι E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (b : HilbertBasis ι ℝ E) (v : ι → F) (hv : Summable (fun i => ‖v i‖ ^ 2)) :
    ∃ T : E →L[ℝ] F, ∀ i, T (b i) = v i :=
  ⟨synthesis b v hv, synthesis_basis b v hv⟩

end DiskDet.Sobolev.Neumann

