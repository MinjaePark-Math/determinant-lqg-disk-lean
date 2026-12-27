import DiskDet.SobolevDisk
import DiskDet.HarmonicMoments
import DiskDet.HarmonicMass
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Smooth compactly supported Dirichlet basis on the disk

The dual harmonic probes are linearly independent in the Dirichlet
completion. Thus a countable dense family of tests has infinitely many
nonzero Gram–Schmidt vectors. Enumerating them gives a Hilbert basis of
smooth tests supported in the open disk.
-/

open MeasureTheory Set TopologicalSpace InnerProductSpace
open scoped RealInnerProductSpace

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicMoments

private def probe (j : ℕ) : Test :=
  ⟨harmonicTest j, harmonicTest_smooth j, harmonicTest_support j⟩

private theorem probe_values (j : ℕ) :
    values (probe j) = HarmonicMass.plane (harmonicTest j) (harmonicTest_smooth j).continuous := by
  apply Lp.ext
  filter_upwards [values_ae (probe j),
    HarmonicMass.plane_ae (harmonicTest j) (harmonicTest_smooth j).continuous] with z hz he
  rw [hz, he]
  change harmonicTest j z = D.indicator (harmonicTest j) z
  by_cases h : z ∈ D
  · exact (Set.indicator_of_mem h _).symm
  · rw [Set.indicator_of_notMem h, image_eq_zero_of_notMem_tsupport
      (fun h' => h (harmonicTest_support j h'))]

private theorem probe_pairing (i j : ℕ) :
    ⟪observe (HarmonicMass.planeMode i), into (probe j)⟫_ℝ = if i = j then 1 else 0 := by
  rw [pairing, probe_values, HarmonicMass.planeMode, HarmonicMass.plane_inner]
  exact harmonic_pairing i j

private theorem probe_independent :
    LinearIndependent ℝ (fun j => into (probe j)) := by
  rw [linearIndependent_iff']
  intro s c h i hi
  have he := congrArg (fun x => ⟪observe (HarmonicMass.planeMode i), x⟫_ℝ) h
  simpa only [inner_sum, real_inner_smul_right, probe_pairing, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, if_pos hi, inner_zero_right] using he

/-- The dual tests detect arbitrarily many independent directions. -/
theorem infinite_dimensional : ¬ FiniteDimensional ℝ H0 := by
  intro h
  exact Module.Finite.not_linearIndependent_of_infinite _ probe_independent

local instance rangeSecond : SecondCountableTopology (LinearMap.range into) :=
  TopologicalSpace.Subtype.secondCountableTopology (LinearMap.range into : Set H0)

local instance rangeSeparable : SeparableSpace (LinearMap.range into) :=
  SecondCountableTopology.to_separableSpace

private def denseTests (n : ℕ) : H0 := (denseSeq (LinearMap.range into) n).val

private theorem denseTests_mem (n : ℕ) : denseTests n ∈ LinearMap.range into :=
  (denseSeq (LinearMap.range into) n).property

private theorem denseTests_dense : DenseRange denseTests := by
  have hd : DenseRange (Subtype.val : LinearMap.range into → H0) :=
    denseRange_subtype_val.mpr dense_into
  exact hd.comp (denseRange_denseSeq _) continuous_subtype_val

private theorem infinite_of_dense_span {ι : Type} {u : ι → H0}
    (hd : (Submodule.span ℝ (range u)).topologicalClosure = ⊤) : Infinite ι := by
  refine ⟨fun h => ?_⟩
  let V := Submodule.span ℝ (range u)
  haveI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (finite_range u)
  apply infinite_dimensional
  apply FiniteDimensional.of_surjective V.subtype
  intro x
  have hx : x ∈ V.topologicalClosure := by
    change V.topologicalClosure = ⊤ at hd
    rw [hd]
    trivial
  change x ∈ closure (V : Set H0) at hx
  rw [V.closed_of_finiteDimensional.closure_eq] at hx
  exact ⟨⟨x, hx⟩, rfl⟩

/-- Removing zeros from a Gram–Schmidt family preserves its span. -/
private theorem trimmed_span (u : ℕ → H0) :
    Submodule.span ℝ (range (fun i : {i | gramSchmidtNormed ℝ u i ≠ 0} =>
      gramSchmidtNormed ℝ u i)) = Submodule.span ℝ (range u) := by
  have he : Submodule.span ℝ (range (gramSchmidtNormed ℝ u)) =
      Submodule.span ℝ (range u) := by
    rw [span_gramSchmidtNormed_range, span_gramSchmidt]
  rw [← he]
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases h : gramSchmidtNormed ℝ u i = 0
    · rw [h]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i, h⟩, rfl⟩

/-- There is a smooth compactly supported orthonormal basis in the disk
Dirichlet completion. Its orthogonality is for the normalized energy. -/
theorem exists_smooth_basis :
    ∃ e : ℕ → Test, Orthonormal ℝ (into ∘ e) ∧
      (Submodule.span ℝ (range (into ∘ e))).topologicalClosure = ⊤ := by
  classical
  let A := {i | gramSchmidtNormed ℝ denseTests i ≠ 0}
  let v : A → H0 := fun i => gramSchmidtNormed ℝ denseTests i
  have hv : Orthonormal ℝ v := gramSchmidtNormed_orthonormal' denseTests
  have he : Submodule.span ℝ (range v) = Submodule.span ℝ (range denseTests) :=
    trimmed_span _
  have hd : (Submodule.span ℝ (range v)).topologicalClosure = ⊤ := by
    rw [he]
    apply top_unique
    intro x _
    exact closure_mono Submodule.subset_span (denseTests_dense x)
  have hr : Submodule.span ℝ (range v) ≤ LinearMap.range into := by
    rw [he]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact denseTests_mem i
  haveI : Infinite A := infinite_of_dense_span hd
  letI : Encodable A := (Set.to_countable A).toEncodable
  letI : Denumerable A := Denumerable.ofEncodableOfInfinite A
  let r := (Denumerable.eqv A).symm
  have hmem (n : ℕ) : ∃ t : Test, into t = (v ∘ r) n :=
    hr (Submodule.subset_span (mem_range_self (r n)))
  choose e he' using hmem
  have hfun : into ∘ e = v ∘ r := funext he'
  refine ⟨e, ?_⟩
  rw [hfun, r.surjective.range_comp]
  exact ⟨hv.comp _ r.injective, hd⟩

/-- The corresponding Hilbert basis with representatives in Test. -/
theorem exists_smooth_hilbertBasis :
    ∃ (e : ℕ → Test) (b : HilbertBasis ℕ ℝ H0), ∀ j, b j = into (e j) := by
  obtain ⟨e, he, hd⟩ := exists_smooth_basis
  exact ⟨e, HilbertBasis.mk he hd.ge, fun j => congrFun (HilbertBasis.coe_mk he hd.ge) j⟩

end DiskDet.Sobolev
