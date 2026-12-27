import DiskDet.CenteredChar
import DiskDet.NeumannBasis
import DiskDet.GaussianBasisLaw

open MeasureTheory Metric Complex Set
open scoped RealInnerProductSpace ComplexConjugate ContDiff
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

noncomputable section
namespace DiskDet.Sobolev.Neumann

open InnerProductSpace HarmonicMass
open scoped InnerProductSpace

open GaussianBasisLaw

/-! # The basis-independent Neumann series
The observation of smooth data pinned to have zero circle average is
determined on a total family by inclusion of compact tests and the
harmonic modes. The adjoint then computes variances in every basis.
-/

def bulkEmb : H0 →L[ℝ] Energy :=
  (Submodule.inclusion bulk_le).mkContinuous 1 (by
    intro x; rw [one_mul]; exact le_rfl)

def modeEmb (j : ℕ) : Energy :=
  ⟨factor • modeGrad j, energySpace.smul_mem _ (smooth_mem _)⟩

theorem basis_inl (B : SmoothBasis) (i : ℕ) :
    basis B (.inl i) = bulkEmb (into (B.e i)) := by rw [basis_eq]; rfl

theorem basis_inr (B : SmoothBasis) (j : ℕ) :
    basis B (.inr j) = modeEmb j := by rw [basis_eq]; rfl

/-- The pinning condition is specified on functions with zero boundary
average whose normalized gradients span a dense subspace. -/
def Pinned (T : Energy →L[ℝ] H0) : Prop :=
  (∀ x : H0, T (bulkEmb x) = observe (toL2 x)) ∧ (∀ j : ℕ, T (modeEmb j) = harmonicImage j)

theorem pinned_of_basis (T : Energy →L[ℝ] H0) (B : SmoothBasis)
    (hl : ∀ i : ℕ, T (basis B (.inl i)) = bulk B.e i)
    (hr : ∀ j : ℕ, T (basis B (.inr j)) = harmonicImage j) :
    Pinned T := by
  refine ⟨?_, fun j => by rw [← basis_inr B]; exact hr j⟩
  have hd : Dense ((Submodule.span ℝ (range (into ∘ B.e))) : Set H0) := by
    intro v
    change v ∈ (Submodule.span ℝ (range (into ∘ B.e))).topologicalClosure
    rw [B.total]
    exact Submodule.mem_top
  have he : T.comp bulkEmb = observe.comp toL2 := by
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨i,rfl⟩
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, toL2_into]
    rw [← basis_inl]
    exact hl i
  exact fun x => DFunLike.congr_fun he x

variable {T : Energy →L[ℝ] H0}

theorem Pinned.on_bulk (h : Pinned T) (B : SmoothBasis) (i : ℕ) :
    T (basis B (.inl i)) = bulk B.e i := by
  rw [basis_inl, h.1, toL2_into]
  rfl

theorem Pinned.on_modes (h : Pinned T) (B : SmoothBasis) (j : ℕ) :
    T (basis B (.inr j)) = harmonicImage j := by
  rw [basis_inr, h.2]

theorem Pinned.unique (h : Pinned T) {S : Energy →L[ℝ] H0} (k : Pinned S) :
    T = S := by
  obtain ⟨B⟩ := has_smooth_basis
  have hh (j) : T (basis B j) = S (basis B j) := by
    cases j with
    | inl i => rw [h.on_bulk, k.on_bulk]
    | inr i => rw [h.on_modes, k.on_modes]
  apply ContinuousLinearMap.ext
  intro x
  have ht := ((basis B).hasSum_repr x).mapL T
  have hs := ((basis B).hasSum_repr x).mapL S
  simp only [map_smul, hh] at ht
  simp only [map_smul] at hs
  exact ht.unique hs

theorem Pinned.summable (h : Pinned T) {ι : Type} (c : HilbertBasis ι ℝ Energy) :
    Summable (fun i => ‖T (c i)‖ ^ 2) := by
  obtain ⟨B⟩ := has_smooth_basis
  have hs : Summable (fun i => ‖T (basis B i)‖ ^ 2) := by
    apply Summable.sum
    · simpa only [Function.comp_def, h.on_bulk] using bulk_summable B.e B.ortho
    · simpa only [Function.comp_def, h.on_modes] using harmonic_summable
  exact (BasisEnergy.hasSum_of_basis T (basis B) c hs).summable

theorem Pinned.variance (h : Pinned T) (B : SmoothBasis) (t : H0) :
    ‖T.adjoint t‖ ^ 2 =
      (∑' i, ⟪bulk B.e i,t⟫_ℝ ^ 2) + ∑' j, ⟪harmonicImage j,t⟫_ℝ ^ 2 := by
  have hv : HasSum (fun j => ⟪T (basis B j),t⟫_ℝ ^ 2) (‖T.adjoint t‖ ^ 2) := by
    convert BasisEnergy.covariance_hasSum T (basis B) t t using 1
    · funext i
      rw [sq, real_inner_comm t (T (basis B i))]
    · exact (real_inner_self_eq_norm_sq _).symm
  rw [← hv.tsum_eq, Summable.tsum_sum
    (hv.summable.comp_injective Sum.inl_injective)
    (hv.summable.comp_injective Sum.inr_injective)]
  simp only [h.on_bulk, h.on_modes]


/-- The law of a series in an arbitrary basis equals the centered
two-block law for every smooth compact bulk basis. -/
theorem Pinned.law (h : Pinned T) (B : SmoothBasis) (c : HilbertBasis ℕ ℝ Energy) :
    seriesLaw (fun i => T (c i)) = (centeredLaw B 1 1).toMeasure := by
  letI : IsProbabilityMeasure (Loops.coordinateLaw 1) := by
    unfold Loops.coordinateLaw
    infer_instance
  letI (v : ℕ → H0) : IsFiniteMeasure (seriesLaw v) := by unfold seriesLaw; infer_instance
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_seriesLaw T c (h.summable c), centered_char, h.variance B]

end DiskDet.Sobolev.Neumann
