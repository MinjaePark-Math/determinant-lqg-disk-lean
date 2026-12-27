import DiskDet.ChartTopology

/-! # The locally compact topological group of disk automorphisms -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart

theorem pole_mul (b c : Chart) : (b*c).a = c.inv.act b.a := by
  have hb := mem_ball_zero_iff.mpr b.ha
  have h := c.inv.interior hb
  apply (b*c).inj (mem_ball_zero_iff.mpr (b*c).ha) h
  rw [act_mul _ _ h,c.right hb]
  simp [act,automorphism]

theorem turn (b : Chart) :
    b.u = b.act 1 * (1 - conj b.a) / (1 - b.a) := by
  have hn : 1 - b.a ≠ 0 := by
    intro h
    have ha := b.ha
    rw [← sub_eq_zero.mp h,norm_one] at ha
    exact lt_irrefl _ ha
  have hd := b.denom (le_of_eq (norm_one (α := ℂ)))
  rw [mul_one] at hd
  rw [act,automorphism,mul_one,mul_assoc,div_mul_cancel₀ _ hd,mul_div_cancel_right₀ _ hn]

theorem continuous_product : Continuous (fun p : Chart × Chart => p.1*p.2) := by
  have ha : Continuous fun p : Chart × Chart => (p.1*p.2).a := by
    simp_rw [pole_mul]
    have hi : Continuous (fun p : Chart × Chart => p.2.inv) :=
      (continuous_snd.inv : Continuous (fun p : Chart × Chart => p.2⁻¹))
    exact cont_act hi (cont_a.comp continuous_fst) fun p => p.1.ha.le
  have h1 : Continuous (fun p : Chart × Chart => (p.1*p.2).act 1) := by
    have he (p : Chart × Chart) : (p.1*p.2).act 1 = p.1.act (p.2.act 1) :=
      circle_mul _ _ ⟨1,norm_one⟩
    simp_rw [he]
    exact cont_act continuous_fst (cont_act continuous_snd continuous_const (by simp))
      fun p => (p.2.circle ⟨1,norm_one⟩).le
  refine continuous_of_pair ?_ ha
  simp_rw [turn]
  apply (h1.mul (continuous_const.sub (Complex.continuous_conj.comp ha))).div
    (continuous_const.sub ha)
  intro p h
  have hlt := (p.1*p.2).ha
  rw [← sub_eq_zero.mp h,norm_one] at hlt
  exact lt_irrefl _ hlt

instance : IsTopologicalGroup Chart where
  continuous_mul := continuous_product
  continuous_inv := continuous_inv

theorem haar_left (M : Measure Chart) [M.IsHaarMeasure] (b : Chart) :
    MeasurePreserving (fun c => b * c) M M := measurePreserving_mul_left M b

theorem exists_haar : ∃ M : Measure Chart, M.IsHaarMeasure ∧ SigmaFinite M ∧ M ≠ 0 :=
  ⟨Measure.haar,inferInstance,inferInstance,NeZero.ne _⟩

end Chart
end DiskDet.Sobolev

