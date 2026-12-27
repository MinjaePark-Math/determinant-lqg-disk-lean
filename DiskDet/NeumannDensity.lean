import DiskDet.NeumannSpace
import DiskDet.ZeroTrace
import DiskDet.ModeGrad
import DiskDet.WirtingerTest
import DiskDet.MomentDense

open MeasureTheory Metric Complex Set
open scoped RealInnerProductSpace ComplexConjugate ContDiff
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

noncomputable section
namespace DiskDet.Sobolev.Neumann

open InnerProductSpace HarmonicMass
open scoped InnerProductSpace

/-! # Completeness of the bulk and harmonic gradients

The compact tests and the harmonic polynomials together span a dense
subspace of the Dirichlet completion of smooth data modulo constants.
-/

theorem test_ortho (g : Grad) (hg : g ∈ energySpace) (h : g ∈ combinedᗮ)
    (t : Test) : ⟪gradients t,g⟫_ℂ = 0 := by
  refine Complex.ext ?_ (curl_mem g hg t)
  have ht : normalized t ∈ combined := Submodule.le_topologicalClosure _
    (Submodule.mem_sup_left (show normalized t ∈ G₀ from ⟨t,rfl⟩))
  have hr := (combined.mem_orthogonal g).mp h _ ht
  change ⟪factor • gradients t,g⟫_ℝ = 0 at hr
  rw [real_inner_smul_left] at hr
  rw [grad_inner_re, Complex.zero_re]
  exact (mul_eq_zero.mp hr).resolve_left factor_pos.ne'

theorem boundary_ortho (g : Grad) (hg : g ∈ energySpace) (h : g ∈ combinedᗮ)
    (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (hz : ∀ z : ℂ, ‖z‖ = 1 → f z = 0) :
    (∫ z in D, g z * conj (gradient f z)) = 0 := by
  obtain ⟨u, hu, he⟩ := zero_trace f hf hz
  have heq : u = diskGrad f hf := Lp.ext (he.trans (diskGrad_ae hf).symm)
  rw [← grad_inner _ hf, ← heq]
  suffices hh : closure (G₀ : Set Grad) ⊆ {v : Grad | ⟪v,g⟫_ℂ = 0} from hh hu
  apply closure_minimal _ (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  rintro _ ⟨t,rfl⟩
  change ⟪factor • gradients t,g⟫_ℂ = 0
  rw [← Complex.coe_smul, inner_smul_left, test_ortho g hg h, mul_zero]

theorem moment_ortho (g : Grad) (h : g ∈ combinedᗮ) (n : ℕ) :
    (∫ z in D, g z * z ^ n) = 0 := by
  apply holomorphic_moments _ _ n
  intro j
  have hm : modeGrad j ∈ combined := Submodule.le_topologicalClosure _
    (Submodule.mem_sup_right (Submodule.subset_span (mem_range_self j)))
  rw [← grad_inner (mode j) (HarmonicMoments.harmonic_smooth j), grad_inner_re]
  exact (combined.mem_orthogonal g).mp h _ hm

theorem no_residual (g : Grad) (hg : g ∈ energySpace) (h : g ∈ combinedᗮ) :
    g = 0 := by
  have hm := (Lp.memLp g).restrict D
  have hz := zero_of_moments g hm
    (mixed_moments g hm (dz_test g hm (boundary_ortho g hg h)) (moment_ortho g h))
  have he (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) : ⟪g,diskGrad f hf⟫_ℝ = 0 := by
    rw [real_inner_comm, ← grad_inner_re, grad_inner]
    have hi : (∫ z in D, g z * conj (gradient f z)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with z he
      simp [he]
    rw [hi,Complex.zero_re]
  exact inner_self_eq_zero.mp (orthogonal_data he _ hg)

/-- Density in the smooth Dirichlet completion, with no approximation
or free-field hypotheses. -/
theorem combined_eq_energySpace : combined = energySpace := by
  refine le_antisymm combined_le ?_
  letI : CompleteSpace (↥combined) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  intro g hg
  have hp : combined.starProjection g ∈ combined := (combined.orthogonalProjection g).property
  have he := no_residual _ (energySpace.sub_mem hg (combined_le hp))
    (Submodule.sub_starProjection_mem_orthogonal (K := combined) g)
  exact (sub_eq_zero.mp he).symm ▸ hp

end DiskDet.Sobolev.Neumann
