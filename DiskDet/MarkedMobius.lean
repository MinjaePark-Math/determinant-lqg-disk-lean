import DiskDet.DiskOrbit
import DiskDet.MobiusChart

/-! The unique fractional-linear map on ordered triples lies in the same
group of charts that acts on the Weyl field and carries Haar measure. -/
open MeasureTheory Complex Set Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
namespace DiskDet.MarkedChart
open Sobolev MobiusChart UniformEmbedding
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

def top (k t : ℝ) : ℂ := (k : ℂ) * I + t + I
def bot (k t : ℝ) : ℂ := (k : ℂ) * I + t - I

theorem bot_lt {k : ℝ} (hk : 0 < k) (t : ℝ) : ‖bot k t‖ < ‖top k t‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  simp only [Complex.sq_norm,top,bot,normSq_apply,add_re,sub_re,mul_re,ofReal_re,I_re,
    ofReal_im,I_im,add_im,sub_im,mul_im]
  nlinarith

theorem top_ne {k : ℝ} (hk : 0 < k) (t : ℝ) : top k t ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (bot_lt hk t))

theorem top_conj {k : ℝ} (hk : 0 < k) (t : ℝ) : conj (top k t) ≠ 0 :=
  (map_ne_zero _).mpr (top_ne hk t)

theorem triple_scale (p q : Triple) : 0 < scale p q :=
  div_pos (sub_pos.mpr q.property.2.2.2.2.2) (sub_pos.mpr p.property.2.2.2.2.2)

theorem pole_ne (p : Triple) : pole p ≠ 0 := norm_pos_iff.mp (show 0 < ‖pole p‖ by rw [pole,p.property.1]; exact one_pos)

def between (p q : Triple) : Chart where
  u := -pole q * conj (top (scale p q) (shift p q)) /
    (pole p * top (scale p q) (shift p q))
  a := pole p * bot (scale p q) (shift p q) / conj (top (scale p q) (shift p q))
  hu := by
    rw [norm_div,norm_mul,norm_neg,norm_conj,norm_mul,show ‖pole q‖ = 1 from q.property.1,
      show ‖pole p‖ = 1 from p.property.1,one_mul,div_self (norm_ne_zero_iff.mpr
        (top_ne (triple_scale p q) _))]
  ha := by
    rw [norm_div,norm_mul,norm_conj,show ‖pole p‖ = 1 from p.property.1,one_mul]
    exact (div_lt_one (norm_pos_iff.mpr (top_ne (triple_scale p q) _))).mpr
      (bot_lt (triple_scale p q) _)

theorem den_form (a z : ℂ) (k t : ℝ) :
    den a k t z = a * top k t - conj (bot k t) * z := by
  simp [den,mid,top,bot]
  ring

theorem num_form (a z : ℂ) (k t : ℝ) :
    num a k t z = a * bot k t - conj (top k t) * z := by
  simp [num,mid,top,bot]
  ring

theorem between_act (p q : Triple) (z : ℂ) :
    (between p q).act z = normalize p q z := by
  let d := top (scale p q) (shift p q)
  let e := bot (scale p q) (shift p q)
  have hd : d ≠ 0 := top_ne (triple_scale p q) _
  have hc : conj d ≠ 0 := top_conj (triple_scale p q) _
  have ha : pole p * conj (pole p) = 1 := by
    rw [mul_conj,normSq_eq_norm_sq,show ‖pole p‖ = 1 from p.property.1,one_pow,ofReal_one]
  have deno : (1 - conj (between p q).a * z) * (pole p * d) =
      den (pole p) (scale p q) (shift p q) z := by
    rw [den_form]
    change (1 - conj (pole p * e / conj d) * z) * (pole p * d) =
      pole p * d - conj e * z
    rw [map_div₀,map_mul,starRingEnd_self_apply]
    field_simp
    linear_combination -conj e * z * ha
  have numer : (between p q).u * (z - (between p q).a) * (pole p * d) =
      pole q * num (pole p) (scale p q) (shift p q) z := by
    rw [num_form]
    change (-pole q * conj d / (pole p * d)) * (z - pole p * e / conj d) * (pole p * d) =
      pole q * (pole p * e - conj d * z)
    have hn := pole_ne p
    field_simp
    ring
  rw [Chart.act,HarmonicKernel.automorphism,← mul_div_assoc,
    ← mul_div_mul_right _ _ (mul_ne_zero (pole_ne p) hd),deno,numer]
  rfl

end DiskDet.MarkedChart
