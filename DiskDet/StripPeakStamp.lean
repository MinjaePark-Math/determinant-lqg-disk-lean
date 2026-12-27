import DiskDet.StripPeakMass

/-! Measurable selection of the first maximizer in a compact time window, with a zero default. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)


local notation "Ω" => FreeSample
variable {a r : ℝ}


def hits (a : ℝ) (f : Motion) := {s ∈ Icc (0:ℝ) 1 | topAt a f s}

theorem hits_compact (a : ℝ) (f : Motion) : IsCompact (hits a f) := by
  have h : IsClosed {s | topAt a f s} := by
    simp only [topAt,setOf_forall]
    exact isClosed_iInter fun t => isClosed_le continuous_const
      (f.continuous.sub (continuous_const.mul continuous_abs))
  exact isCompact_Icc.inter_right h

def stamp (a : ℝ) (f : Motion) := sInf (hits a f)

theorem stamp_spec {f : Motion} (h : f ∈ peakIn a (Icc 0 1)) :
    stamp a f ∈ hits a f := by
  obtain ⟨s,hs,h⟩ := h
  exact (hits_compact a f).sInf_mem ⟨s,hs,h⟩

theorem stamp_meas (a : ℝ) : Measurable (stamp a) := by
  apply measurable_of_Iic
  intro t
  let E := peakIn a (Icc 0 1)
  have hm : MeasurableSet E := (peak_closed a isCompact_Icc).measurableSet
  have he : stamp a ⁻¹' Iic t = (Eᶜ ∩ (fun _ : Motion => (0:ℝ)) ⁻¹' Iic t) ∪
      peakIn a (Icc 0 (min 1 t)) := by
    ext f
    constructor
    · intro hf
      by_cases h : f ∈ E
      · have hs := stamp_spec h
        exact Or.inr ⟨_,⟨hs.1.1,le_min hs.1.2 hf⟩,hs.2⟩
      · have he : hits a f = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          (fun s hs => h ⟨s,hs.1,hs.2⟩)
        exact Or.inl ⟨h,by simpa [stamp,he] using hf⟩
    rintro (⟨h,hf⟩|⟨s,hs,ht⟩)
    · have he : hits a f = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun s hs => h ⟨s,hs.1,hs.2⟩)
      simpa [stamp,he] using hf
    have hm' := le_min_iff.mp hs.2
    exact (csInf_le (hits_compact a f).bddBelow
      (show s ∈ hits a f from ⟨⟨hs.1,hm'.1⟩,ht⟩)).trans hm'.2
  rw [he]
  exact (hm.compl.inter (measurable_const measurableSet_Iic)).union
    (peak_closed a isCompact_Icc).measurableSet

end DiskDet.DiameterGreen.Grid
