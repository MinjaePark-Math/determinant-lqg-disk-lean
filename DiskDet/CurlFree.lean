import DiskDet.WeakGradient

/-! # The gradient subspace on the disk

Converses here are proved by testing the orthogonal residual.
The disk is simply connected, and the mixed moments give a direct
proof of the curl criterion without a regularity assumption.
-/
open MeasureTheory Complex Set Metric InnerProductSpace
open scoped RealInnerProductSpace ComplexConjugate ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 750000
noncomputable section
namespace DiskDet.Sobolev.Neumann
open HarmonicMass

def CurlFree (g : Grad) : Prop := ∀ t : Test, (⟪gradients t,g⟫_ℂ).im = 0

theorem extend_tests {g : Grad} (h : ∀ t : Test, ⟪gradients t,g⟫_ℂ = 0)
    (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (hz : ∀ z : ℂ, ‖z‖ = 1 → f z = 0) :
    (∫ z in D, g z * conj (gradient f z)) = 0 := by
  obtain ⟨u, hu, he⟩ := zero_trace f hf hz
  have heq : u = diskGrad f hf := Lp.ext (he.trans (diskGrad_ae hf).symm)
  rw [← grad_inner _ hf, ← heq]
  suffices hh : closure (G₀ : Set Grad) ⊆ {v : Grad | ⟪v,g⟫_ℂ = 0} from hh hu
  apply closure_minimal _ (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  rintro _ ⟨t,rfl⟩
  change ⟪factor • gradients t,g⟫_ℂ = 0
  rw [← Complex.coe_smul, inner_smul_left, h t, mul_zero]

theorem residual_zero (g : Grad) (hs : g ∈ diskOnly ℂ) (hc : CurlFree g)
    (h : g ∈ combinedᗮ) : g = 0 := by
  have ht (t : Test) : ⟪gradients t,g⟫_ℂ = 0 := by
    refine Complex.ext ?_ (hc t)
    have hb : normalized t ∈ combined := Submodule.le_topologicalClosure _
      (Submodule.mem_sup_left (show normalized t ∈ G₀ from ⟨t,rfl⟩))
    have hr := (combined.mem_orthogonal g).mp h _ hb
    change ⟪factor • gradients t,g⟫_ℝ = 0 at hr
    rw [real_inner_smul_left] at hr
    rw [grad_inner_re, Complex.zero_re]
    exact (mul_eq_zero.mp hr).resolve_left factor_pos.ne'
  have hm := (Lp.memLp g).restrict D
  exact diskOnly_zero ℂ hs (zero_of_moments g hm
    (mixed_moments g hm (dz_test g hm (extend_tests ht)) (moment_ortho g h)))

theorem energy_iff_curl (g : Grad) :
    g ∈ energySpace ↔ g ∈ diskOnly ℂ ∧ CurlFree g := by
  refine ⟨fun hg => ⟨energy_support hg,curl_mem g hg⟩, ?_⟩
  rintro ⟨hs,hc⟩
  have hp : energySpace.starProjection g ∈ energySpace :=
    (energySpace.orthogonalProjection g).property
  have hr : g - energySpace.starProjection g ∈ combinedᗮ := by
    rw [combined_eq_energySpace]
    exact Submodule.sub_starProjection_mem_orthogonal g
  have hcurl : CurlFree (g - energySpace.starProjection g) := by
    intro t
    rw [inner_sub_right, Complex.sub_im,hc t,curl_mem _ hp t,sub_zero]
  have he := residual_zero _ ((diskOnly ℂ).sub_mem hs (energy_support hp)) hcurl hr
  exact (sub_eq_zero.mp he).symm ▸ hp

theorem WeakGrad.energy {f : Plain} {g : Grad} (h : WeakGrad f g) (hs : g ∈ diskOnly ℂ) :
    g ∈ energySpace := (energy_iff_curl g).mpr ⟨hs,h.curl⟩

/-- Uniqueness for a weak gradient equal to zero and zero integral.
For the holomorphic moments use real-valuedness and the same zero-trace tests.
-/
theorem zero_mean_const {f : Plain} (hf : f ∈ diskOnly ℝ) (h : WeakGrad f 0)
    (hm : (∫ z in D, f z) = 0) : f = 0 := by
  have ht (t : Test) : ⟪gradients t,realVec f⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h t, inner_zero_right,neg_zero,map_zero]
  let g := realVec f
  have hg := (Lp.memLp g).restrict D
  have hdz := dz_test g hg (extend_tests ht)
  have ha : ∀ᵐ z ∂volume.restrict D, g z = (f z : ℂ) :=
    ae_restrict_of_ae (realVec_ae f)
  have hr : ∀ᵐ z ∂volume.restrict D, conj (g z) = g z := by
    filter_upwards [ha] with z he
    rw [he,conj_ofReal]
  have hp (n : ℕ) : (∫ z in D, g z * z ^ n) = 0 := by
    cases n with
    | zero =>
      simp only [pow_zero,mul_one]
      rw [integral_congr_ae ha,integral_complex_ofReal,hm,ofReal_zero]
    | succ n => exact pure_moment_zero hr hdz n
  have hz := zero_of_moments g hg (mixed_moments g hg hdz hp)
  apply diskOnly_zero ℝ hf
  filter_upwards [ha,hz] with z he hz
  exact Complex.ofReal_eq_zero.mp (he.symm.trans hz)

end DiskDet.Sobolev.Neumann
