import DiskDet.DiskSchwarz
import DiskDet.BoundaryAction

/-! # The disk group and its action on boundary marks -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open UniformEmbedding

theorem determined (b c : Chart) (h : EqOn b.act c.act D) : b = c := by
  have hp : b.a = c.a := by
    apply c.inj (mem_ball_zero_iff.mpr b.ha) (mem_ball_zero_iff.mpr c.ha)
    rw [← h (mem_ball_zero_iff.mpr b.ha)]
    simp [act,automorphism]
  have hz : (0 : ℂ) ∈ D := mem_ball_self (by norm_num)
  have hw : (1 / 2 : ℂ) ∈ D := by rw [mem_ball_zero_iff]; norm_num [norm_div]
  obtain ⟨z,hz,hne⟩ : ∃ z ∈ D, z ≠ c.a := by
    by_cases ha : (0 : ℂ) = c.a
    · exact ⟨_,hw,by rw [← ha]; norm_num⟩
    exact ⟨_,hz,ha⟩
  have he := h hz
  simp only [act,automorphism,hp] at he
  have hu := mul_right_cancel₀ (div_ne_zero (sub_ne_zero.mpr hne)
    (c.denom (mem_ball_zero_iff.mp hz).le)) he
  cases b
  cases c
  simp only at hu hp
  congr

theorem composition (b c : Chart) : ∃ d : Chart, EqOn (b.act ∘ c.act) d.act D := by
  have hl : LeftInvOn (c.inv.act ∘ b.inv.act) (b.act ∘ c.act) D := fun z hz => by
    simp only [Function.comp_apply,b.left (c.interior hz),c.left hz]
  have hr : LeftInvOn (b.act ∘ c.act) (c.inv.act ∘ b.inv.act) D := fun z hz => by
    simp only [Function.comp_apply,c.right (b.inv.interior hz),b.right hz]
  obtain ⟨d,hd,_⟩ := classify (b.differentiableOn.comp c.differentiableOn c.mapsTo)
    (c.inv.differentiableOn.comp b.inv.differentiableOn b.inv.mapsTo)
    (b.mapsTo.comp c.mapsTo) (c.inv.mapsTo.comp b.inv.mapsTo) hl hr
  exact ⟨d,hd⟩

instance : One Chart := ⟨⟨1,0,norm_one,by simp⟩⟩
instance : Mul Chart := ⟨fun b c => (composition b c).choose⟩
instance : Inv Chart := ⟨Chart.inv⟩

theorem act_mul (b c : Chart) {z : ℂ} (hz : z ∈ D) :
    (b*c).act z = b.act (c.act z) := ((composition b c).choose_spec hz).symm

@[simp] theorem act_one (z : ℂ) : (1 : Chart).act z = z := by
  change automorphism 1 0 z = _
  simp [automorphism]

instance : Group Chart where
  mul_assoc a b c := determined _ _ fun z hz => by
    rw [act_mul _ _ hz, act_mul _ _ (c.interior hz),act_mul _ _ hz,act_mul _ _ hz]
  one_mul a := determined _ _ fun z hz => by rw [act_mul _ _ hz,act_one]
  mul_one a := determined _ _ fun z hz => by rw [act_mul _ _ hz,act_one]
  inv_mul_cancel a := determined _ _ fun z hz => by
    rw [act_mul _ _ hz,act_one]
    exact a.left hz

theorem circle_mul (b c : Chart) (x : Boundary) :
    (b*c).act x = b.act (c.act x) := by
  have he : EqOn (b*c).act (b.act ∘ c.act) D := fun _ hz => act_mul b c hz
  have hc (a : Chart) : ContinuousOn a.act (closure D) := by
    rw [D,closure_ball _ (by norm_num)]
    exact fun z hz => (a.regular (mem_closedBall_zero_iff.mp hz)).continuousAt.continuousWithinAt
  have hm : MapsTo c.act (closure D) (closure D) := c.mapsTo.closure_of_continuousOn (hc c)
  apply he.of_subset_closure (hc _) ((hc b).comp (hc c) hm) subset_closure (Subset.refl _)
  rw [D,closure_ball _ (by norm_num),mem_closedBall_zero_iff]
  exact x.property.le

def mark (a : Chart) : Boundary := ⟨a.act 1,a.circle ⟨1,norm_one⟩⟩

theorem move_mark (b c : Chart) : b.move (mark c) = mark (b⁻¹ * c) :=
  Subtype.ext (circle_mul b⁻¹ c ⟨1,norm_one⟩).symm

end Chart
end DiskDet.Sobolev

