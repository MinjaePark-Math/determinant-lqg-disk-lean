import DiskDet.MarkedSample

/-! Order preservation on the circle. In the real coordinate with pole p,
the affine slope is |1 - conjugate(a) p|²/(1 - |a|²), strictly positive. -/
open MeasureTheory Complex Set Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
namespace DiskDet.MarkedChart
open Sobolev MobiusChart UniformEmbedding
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable (c : Chart)

def denom (p : ℂ) := 1 - conj c.a * p
def delta := 1 - ‖c.a‖^2

theorem delta_pos : 0 < delta c := by unfold delta; nlinarith [c.ha,norm_nonneg c.a]

theorem denom_ne (p : Boundary) : denom c p ≠ 0 := c.denom p.property.le

theorem unit_ne : c.u ≠ 0 := norm_pos_iff.mp (by rw [c.hu]; exact one_pos)

theorem act_diff (p x : Boundary) :
    c.act p - c.act x = c.u * (delta c : ℂ) * (p.val - x.val) / (denom c p * denom c x) := by
  have e : (delta c : ℂ) = 1 - c.a * conj c.a := by
    rw [mul_conj,normSq_eq_norm_sq,delta,ofReal_sub,ofReal_one]
  change c.u * ((p.val - c.a) / denom c p) - c.u * ((x.val - c.a) / denom c x) = _
  have hp := denom_ne c p
  have hx := denom_ne c x
  rw [e]
  field_simp
  unfold denom
  ring

theorem act_ne {p x : Boundary} (h : p ≠ x) : c.act p ≠ c.act x := by
  have hx : p.val - x.val ≠ 0 := sub_ne_zero.mpr (fun e => h (Subtype.ext e))
  rw [← sub_ne_zero,act_diff]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (unit_ne c)
    (ofReal_ne_zero.mpr (delta_pos c).ne')) hx) (mul_ne_zero (denom_ne c p) (denom_ne c x))

theorem cayley_diff {p x y : ℂ} (hx : p ≠ x) (hy : p ≠ y) :
    cayley p y - cayley p x = 2 * I * p * (y-x) / ((p-y)*(p-x)) := by
  unfold cayley
  have ha := sub_ne_zero.mpr hx
  have hb := sub_ne_zero.mpr hy
  field_simp
  ring

theorem act_pole (p : Boundary) :
    c.act p = c.u * p.val * conj (denom c p) / denom c p := by
  have h : p.val * conj p.val = 1 := by
    rw [mul_conj,normSq_eq_norm_sq,p.property,one_pow,ofReal_one]
  change c.u * ((p.val - c.a) / denom c p) = _
  rw [← mul_div_assoc]
  congr 1
  unfold denom
  rw [map_sub,map_one,map_mul,starRingEnd_self_apply]
  linear_combination c.u * c.a * h

theorem affine_diff {p x y : Boundary} (hx : p ≠ x) (hy : p ≠ y) :
    cayley (c.act p) (c.act y) - cayley (c.act p) (c.act x) =
      ((‖denom c p‖^2 / delta c : ℝ) : ℂ) * (cayley p y - cayley p x) := by
  have h₁ : p.val ≠ x.val := fun e => hx (Subtype.ext e)
  have h₂ : p.val ≠ y.val := fun e => hy (Subtype.ext e)
  rw [cayley_diff (act_ne c hx) (act_ne c hy),cayley_diff h₁ h₂,
    act_diff c y x,act_diff c p y,act_diff c p x,act_pole c p,
    ofReal_div,Complex.sq_norm,← mul_conj]
  have hd := ofReal_ne_zero.mpr (delta_pos c).ne'
  have hu := unit_ne c
  have hp := denom_ne c p
  have ha := denom_ne c x
  have hb := denom_ne c y
  have h₃ := sub_ne_zero.mpr h₁
  have h₄ := sub_ne_zero.mpr h₂
  field_simp

theorem preserve {p x y : Boundary} (hx : p ≠ x) (hy : p ≠ y) :
    (cayley (c.act p) (c.act x)).re < (cayley (c.act p) (c.act y)).re ↔
      (cayley p x).re < (cayley p y).re := by
  have h := congrArg Complex.re (affine_diff c hx hy)
  simp only [sub_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at h
  have ht := div_pos (pow_pos (norm_pos_iff.mpr (denom_ne c p)) 2) (delta_pos c)
  rw [← sub_pos, h, mul_pos_iff_of_pos_left ht,sub_pos]

end DiskDet.MarkedChart
