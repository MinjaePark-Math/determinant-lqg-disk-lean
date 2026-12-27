import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact
import DiskDet.SobolevInjection
import DiskDet.DiskTorus
import DiskDet.SobolevBasis
import DiskDet.CompactSpectrum
import DiskDet.SpectralTrace

/-! # Countable positive spectrum of the conformal Dirichlet problem -/
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open InnerProductSpace
open scoped ContDiff Real

private theorem index_infinite {ι : Type} (b : HilbertBasis ι ℝ H0) : Infinite ι := by
  refine ⟨fun _ => ?_⟩
  let V := Submodule.span ℝ (range b)
  haveI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (finite_range b)
  apply infinite_dimensional
  apply FiniteDimensional.of_surjective V.subtype
  intro x
  have hx : x ∈ V.topologicalClosure := by rw [show V.topologicalClosure = ⊤ from b.dense_span]; trivial
  change x ∈ closure (V : Set H0) at hx
  rw [V.closed_of_finiteDimensional.closure_eq] at hx
  exact ⟨⟨x,hx⟩,rfl⟩

private theorem index_countable {ι : Type} (b : HilbertBasis ι ℝ H0) : Countable ι := by
  have hs := (disk_trace b b.orthonormal).countable_support
  have he : Function.support (fun j => ‖includeDual (b j)‖ ^ 2) = univ := by
    apply eq_univ_of_forall
    intro i
    have he : ‖includeDual (b i)‖ = ‖mass (b i)‖ :=
      (InnerProductSpace.toDual ℝ H0).norm_map (mass (b i))
    have hn : mass (b i) ≠ 0 := by
      intro h
      apply b.orthonormal.ne_zero i
      apply energy_observation_injective
      change mass (b i) = mass 0
      rw [h,map_zero]
    exact pow_ne_zero 2 (he.symm ▸ norm_ne_zero_iff.mpr hn)
  rw [he] at hs
  exact countable_univ_iff.mp hs

variable {σ : ℂ → ℝ} (hσ : ContDiff ℝ ∞ σ)

/-- The eigenvalues are listed with multiplicity in a Hilbert basis for
the normalized Dirichlet energy. Their order is immaterial. -/
structure System {σ : ℂ → ℝ} (hσ : ContDiff ℝ ∞ σ) where
  basis : HilbertBasis ℕ ℝ H0
  eigen : ℕ → ℝ
  pos : ∀ i, 0 < eigen i
  equation : ∀ i, resolvent hσ (basis i) = (eigen i)⁻¹ • basis i

theorem system_exists : Nonempty (System hσ) := by
  classical
  obtain ⟨ι,b,r,hp,he⟩ := diagonalize (symmetric hσ) (fun _ => positive hσ)
    (resolvent_compact hσ)
  letI := index_infinite b
  letI := index_countable b
  letI : Encodable ι := Encodable.ofCountable ι
  letI : Denumerable ι := Denumerable.ofEncodableOfInfinite ι
  let e := (Denumerable.eqv ι).symm
  have hd : (Submodule.span ℝ (range (b ∘ e))).topologicalClosure = ⊤ := by
    rw [e.surjective.range_comp,b.dense_span]
  refine ⟨HilbertBasis.mk (b.orthonormal.comp e e.injective) hd.ge,
    fun i => (r (e i))⁻¹,fun i => inv_pos.mpr (hp _),?_⟩
  intro i
  rw [HilbertBasis.coe_mk,inv_inv]
  exact he _

def system : System hσ := Classical.choice (system_exists hσ)

variable {hσ} (S : System hσ)

theorem System.weak (i : ℕ) (v : H0) :
    2 * π * ⟪S.basis i,v⟫_ℝ = S.eigen i * ⟪weighted hσ (S.basis i),weighted hσ v⟫_ℝ := by
  have h := resolvent_form hσ (S.basis i) v
  rw [S.equation,real_inner_smul_left] at h
  have hp := S.pos i
  field_simp at h
  linarith

theorem System.inverse_square :
    Summable (fun i => ((S.eigen i)⁻¹)^2) := by
  have h := square_trace hσ S.basis.orthonormal
  simpa only [S.equation,norm_smul,S.basis.orthonormal.1,mul_one,Real.norm_eq_abs,sq_abs] using h

end DiskDet.Sobolev.Spectral

