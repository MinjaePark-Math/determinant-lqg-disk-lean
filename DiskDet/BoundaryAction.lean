import DiskDet.RadialRecovery

/-! # The actual inverse action on boundary marks -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open UniformEmbedding
variable (c : Chart)

theorem circle (x : Boundary) : ‖c.act x‖ = 1 := by
  have h : ‖-c.a‖ < 1 := by rw [norm_neg]; exact c.ha
  have he : c.act x = c.u * diskMap (-c.a) x.val := by
    simp [diskMap,act,automorphism,sub_eq_add_neg]
  rw [he,norm_mul,c.hu,norm_diskMap h,one_mul]

def move (x : Boundary) : Boundary := ⟨c.inv.act x,c.inv.circle x⟩

theorem move_cancel (x : Boundary) : c.act (c.move x) = x.val := by
  suffices h : ∀ d : Chart, d.inv.act (d.act x) = x.val by
    simpa only [move,inv_inv] using h c.inv
  intro d
  have h := d.inv.denom (d.circle x).le
  have e := d.denom x.property.le
  change conj d.u * ((d.act x - d.inv.a) / (1 - conj d.inv.a * d.act x)) = x.val
  rw [← mul_div_assoc,div_eq_iff h]
  simp only [act,automorphism,inv,map_mul,map_neg]
  let z := x.val
  let r := (z - d.a) / (1 - conj d.a * z)
  have hr : r * (1 - conj d.a * z) = z - d.a := div_mul_cancel₀ _ e
  change conj d.u * (d.u * r - -d.u * d.a) =
    z * (1 - -conj d.u * conj d.a * (d.u * r))
  linear_combination z * d.rot + d.u * conj d.u * hr

def rotate (u : ℂ) (hu : ‖u‖ = 1) : Chart :=
  ⟨conj u,0,by rw [norm_conj,hu],by simp⟩

theorem rotate_move (u : ℂ) (hu : ‖u‖ = 1) (x : Boundary) :
    ((rotate u hu).move x).val = u * x.val := by
  simp [move,rotate,inv,act,automorphism]

def translate (z : D) : Chart :=
  ⟨1,-z.val,norm_one,by rw [norm_neg]; exact mem_ball_zero_iff.mp z.property⟩

theorem translate_act (z : D) (w : ℂ) : (translate z).act w = diskMap z.val w := by
  simp [translate,act,automorphism,diskMap]

theorem translate_move (z : D) (x : Boundary) :
    diskMap z.val ((translate z).move x).val = x.val := by
  rw [← translate_act,move_cancel]

end Chart
end DiskDet.Sobolev

