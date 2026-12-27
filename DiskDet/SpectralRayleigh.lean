import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact
import DiskDet.SobolevInjection
import DiskDet.DiskTorus
import DiskDet.SobolevBasis

/-! # Maximizing the Rayleigh quotient on an invariant subspace -/
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000
noncomputable section
namespace DiskDet.Sobolev.Spectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} (hs : T.toLinearMap.IsSymmetric)
    (hp : ∀ x : H, x ≠ 0 → 0 < ⟪T x,x⟫) {V : Submodule ℝ H}
    (hi : ∀ x ∈ V, T x ∈ V)

def valuesOn (T : H →L[ℝ] H) (V : Submodule ℝ H) :=
  {r : ℝ | ∃ x ∈ V, ‖x‖ = 1 ∧ ⟪T x,x⟫ = r}

theorem bounded (T : H →L[ℝ] H) (V : Submodule ℝ H) :
    BddAbove (valuesOn T V) := by
  refine ⟨‖T‖,?_⟩
  rintro _ ⟨x,_,hx,rfl⟩
  have he := T.le_opNorm x
  rw [hx,mul_one] at he
  exact (real_inner_le_norm _ _).trans (by rw [hx,mul_one]; exact he)

theorem normalize {x : H} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

include hp in
theorem top_pos (hv : V ≠ ⊥) : 0 < sSup (valuesOn T V) := by
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := normalize hne
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  exact (hp u hn).trans_le (le_csSup (bounded T V) ⟨u,V.smul_mem _ hv,hu,rfl⟩)

include hp hs hi in
theorem unit_bound {v : H} (hv : v ∈ V) (hn : ‖v‖ = 1) :
    ‖T v‖ ≤ sSup (valuesOn T V) := by
  have hv' : v ≠ 0 := by intro h; simp [h] at hn
  have htv : T v ≠ 0 := by
    intro he
    have h := hp v hv'
    rw [he,inner_zero_left] at h
    exact (lt_irrefl _) h
  let u := ‖T v‖⁻¹ • T v
  have hu := normalize htv
  have h₁ := le_csSup (bounded T V) (show ⟪T v,v⟫ ∈ valuesOn T V from ⟨v,hv,hn,rfl⟩)
  have h₂ := le_csSup (bounded T V) (show ⟪T u,u⟫ ∈ valuesOn T V from
    ⟨u,V.smul_mem _ (hi v hv),hu,rfl⟩)
  have hx : 0 ≤ ⟪T (v-u),v-u⟫ := by
    by_cases h : v-u = 0
    · rw [h,inner_zero_right]
    · exact (hp _ h).le
  have he : ⟪T u,v⟫ = ⟪T v,u⟫ := (hs u v).trans (real_inner_comm _ _)
  have hw : ⟪T v,u⟫ = ‖T v‖ := by
    rw [show u = ‖T v‖⁻¹ • T v from rfl,real_inner_smul_right,real_inner_self_eq_norm_sq]
    rw [sq,← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr htv),one_mul]
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,he,hw] at hx
  linarith

include hp hs hi in
theorem residual {v : H} (hv : v ∈ V) (hn : ‖v‖ = 1)
    (hC : 0 < sSup (valuesOn T V)) :
    let c := sSup (valuesOn T V)
    ‖T v - c • v‖^2 ≤ 2*c^2 - 2*c*⟪T v,v⟫ := by
  intro c
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos hC,hn,mul_one]
  have hb : ‖T v‖^2 ≤ c^2 := pow_le_pow_left₀ (norm_nonneg _) (unit_bound hs hp hi hv hn) 2
  linarith

end DiskDet.Sobolev.Spectral

