import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact
import DiskDet.SobolevInjection
import DiskDet.DiskTorus
import DiskDet.SobolevBasis

/-! # Compactness of the flat Dirichlet mass form from its square trace -/
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000
noncomputable section
namespace DiskDet.Sobolev.Spectral

open InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (b : HilbertBasis ℕ ℝ H)

def piece (i : ℕ) : H →L[ℝ] H := (innerSL ℝ (b i)).smulRight (T (b i))

omit [CompleteSpace H] in
theorem piece_apply (i : ℕ) (x : H) : piece T b i x = ⟪b i,x⟫_ℝ • T (b i) := rfl

omit [CompleteSpace H] in
theorem op_bound (s : Finset ℕ) :
    ‖∑ i ∈ s, piece T b i‖ ≤ Real.sqrt (∑ i ∈ s, ‖T (b i)‖ ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  rw [ContinuousLinearMap.sum_apply]
  simp only [piece_apply]
  apply (norm_sum_le _ _).trans
  simp_rw [norm_smul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm]
  exact (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖⟪b i,x⟫_ℝ‖)
    (fun i => ‖T (b i)‖)).trans (mul_le_mul_of_nonneg_right
      (b.orthonormal.sum_inner_products_le x) (by positivity))

theorem piece_sum (hs : Summable (fun i => ‖T (b i)‖^2)) : HasSum (piece T b) T := by
  have ht : Summable (piece T b) := by
    apply summable_iff_vanishing_norm.mpr
    intro ε hε
    obtain ⟨s,h⟩ := summable_iff_vanishing_norm.mp hs (ε^2) (by positivity)
    refine ⟨s,fun t hd => (op_bound T b t).trans_lt ?_⟩
    have he := h t hd
    rw [Real.norm_eq_abs] at he
    exact (Real.sqrt_lt (by positivity) hε.le).mpr ((le_abs_self _).trans_lt he)
  obtain ⟨S,hS⟩ := ht
  have he : S = T := by
    ext x
    have hx := (ContinuousLinearMap.apply ℝ H x).hasSum hS
    have hy := T.hasSum (b.hasSum_repr x)
    simp only [ContinuousLinearMap.apply_apply,piece_apply,HilbertBasis.repr_apply_apply,
      map_smul] at hx hy
    exact hx.unique hy
  exact he ▸ hS

omit [CompleteSpace H] in
theorem compact_piece (i : ℕ) : IsCompactOperator (piece T b i) := by
  let f : H → ℝ := innerSL ℝ (b i)
  have hf : Continuous f := (innerSL ℝ (b i)).continuous
  have h : f 0 = 0 := map_zero (innerSL ℝ (b i))
  let g := fun t : ℝ => t • T (b i)
  have hg : Continuous g := continuous_id.smul continuous_const
  have hI : Icc (-1:ℝ) 1 ∈ 𝓝 (f 0) := by rw [h]; exact Icc_mem_nhds (by norm_num) (by norm_num)
  refine (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).mpr
    ⟨f ⁻¹' Icc (-1) 1,hf.continuousAt.preimage_mem_nhds hI,g '' Icc (-1) 1,isCompact_Icc.image hg,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨f x,hx,rfl⟩

theorem compact_of_square (hs : Summable (fun i => ‖T (b i)‖^2)) :
    IsCompactOperator T := by
  apply isCompactOperator_of_tendsto (F := fun s : Finset ℕ => ∑ i ∈ s, piece T b i) (piece_sum T b hs)
  filter_upwards with s
  change (∑ i ∈ s, piece T b i) ∈ compactOperator (RingHom.id ℝ) H H
  exact Submodule.sum_mem _ (fun i _ => compact_piece T b i)

def mass : H0 →L[ℝ] H0 := observe.comp toL2

theorem mass_compact : IsCompactOperator mass := by
  obtain ⟨_,b,_⟩ := exists_smooth_hilbertBasis
  apply compact_of_square mass b
  have he (i : ℕ) : ‖includeDual (b i)‖ = ‖mass (b i)‖ :=
    (InnerProductSpace.toDual ℝ H0).norm_map (mass (b i))
  simpa only [he] using disk_trace b b.orthonormal

end DiskDet.Sobolev.Spectral

