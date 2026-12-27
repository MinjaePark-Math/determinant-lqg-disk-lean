import DiskDet.StripRamp

/-! Compact windows detect ties of the global maximum by closed events. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)

def topAt (a : ℝ) (f : Motion) (s : ℝ) :=
  ∀ t : ℝ, f t - drift a * |t| ≤ f s - drift a * |s|

def peakIn (a : ℝ) (K : Set ℝ) := {f : Motion | ∃ s ∈ K, topAt a f s}

theorem peak_closed (a : ℝ) {K : Set ℝ} (hk : IsCompact K) : IsClosed (peakIn a K) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have he : peakIn a K = Prod.fst '' {z : Motion × K | topAt a z.1 z.2.val} := by
    ext f
    exact ⟨fun ⟨s,hs,h⟩ => ⟨(f,⟨s,hs⟩),h,rfl⟩,by
      rintro ⟨⟨g,s⟩,hg,rfl⟩
      exact ⟨s.val,s.property,hg⟩⟩
  rw [he]
  apply isClosedMap_fst_of_compactSpace
  simp only [topAt,setOf_forall]
  apply isClosed_iInter
  intro t
  apply isClosed_le
  · exact ((continuous_eval_const _).comp continuous_fst).sub continuous_const
  · exact (continuous_fst.eval (continuous_subtype_val.comp continuous_snd)).sub
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd).abs)

def tie (a p q : ℝ) (n : ℕ) :=
  peakIn a (Icc (-(n:ℝ)) p) ∩ peakIn a (Icc q (n:ℝ))

theorem tie_meas (a p q : ℝ) (n : ℕ) : MeasurableSet (tie a p q n) :=
  ((peak_closed a isCompact_Icc).inter (peak_closed a isCompact_Icc)).measurableSet

theorem ramp_lt {p q s t : ℝ} (h : p < q) (hs : s ≤ p) (ht : q ≤ t) :
    ramp p q s < ramp p q t := by
  simp only [ramp,ContinuousMap.coe_mk,abs_of_nonpos (sub_nonpos.mpr hs),
    abs_of_nonpos (sub_nonpos.mpr (hs.trans h.le)),abs_of_nonneg (sub_nonneg.mpr ht),
    abs_of_nonneg (sub_nonneg.mpr (h.le.trans ht))]
  linarith

theorem ties_disjoint (a : ℝ) {p q : ℝ} (h : p < q) (n : ℕ) :
    Pairwise (Function.onFun Disjoint (fun u => moved A p q u ⁻¹' tie a p q n)) := by
  have ht (u v : ℝ) (hu : u < v) (ω : FreeSample)
      (h₁ : moved A p q u ω ∈ tie a p q n) (h₂ : moved A p q v ω ∈ tie a p q n) : False := by
    obtain ⟨s,hs,hx⟩ := h₁.1
    obtain ⟨t,ht,hy⟩ := h₂.2
    have hleft := hx t
    have hright := hy s
    simp only [moved,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul] at hleft hright
    have hp := mul_pos (sub_pos.mpr hu) (sub_pos.mpr (ramp_lt h hs.2 ht.1))
    linarith only [hp,hleft,hright]
  intro u v huv
  apply Set.disjoint_left.mpr
  intro ω hx hy
  exact (lt_or_gt_of_ne huv).elim (fun e => ht u v e ω hx hy) (fun e => ht v u e ω hy hx)

end DiskDet.DiameterGreen.Grid
