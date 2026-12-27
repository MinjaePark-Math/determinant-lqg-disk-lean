import DiskDet.StripUniqueMaximum

/-! A measurable centering time for the drifted radial trajectory. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)

variable {a : ℝ}

theorem measurable_choice (ha : a ∈ Ioo (0:ℝ) 2) :
    ∃ T : FreeSample → ℝ, Measurable T ∧
      ∀ᵐ ω ∂freeSource, topAt a (path A ω) (T ω) := by
  classical
  obtain ⟨E,he,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp (unique_maximum A ha))
  have hu (ω) (h : ω ∉ E) : ∃! s, topAt a (path A ω) s :=
    by_contra (fun hh => h (he hh))
  let T := fun ω => if h : ω ∉ E then (hu ω h).exists.choose else (0:ℝ)
  have hs (ω) (h : ω ∉ E) : topAt a (path A ω) (T ω) := by
    simp only [T,dif_pos h]
    exact (hu ω h).exists.choose_spec
  refine ⟨T,measurable_of_Iic ?_,?_⟩
  · intro t
    have heq : T ⁻¹' Iic t =
        (E ∩ (fun _ : FreeSample => (0:ℝ)) ⁻¹' Iic t) ∪
          (Eᶜ ∩ ⋃ n : ℕ, path A ⁻¹' peakIn a (Icc (-(n:ℝ)) t)) := by
      ext ω
      by_cases h : ω ∈ E
      · simp [h,T]
      simp only [mem_preimage,mem_Iic,mem_union,mem_inter_iff,mem_compl_iff,h,
        false_and,false_or,not_false_eq_true,true_and,mem_iUnion]
      constructor
      · intro ht
        obtain ⟨n,hn⟩ := exists_nat_gt (-(T ω))
        exact ⟨n,T ω,⟨by linarith,ht⟩,hs ω h⟩
      rintro ⟨n,s,hs',hx⟩
      exact (hu ω h).unique (hs ω h) hx |>.trans_le hs'.2
    rw [heq]
    exact (hm.inter (measurable_const measurableSet_Iic)).union (hm.compl.inter
      (MeasurableSet.iUnion fun n => path_meas A (peak_closed a isCompact_Icc).measurableSet))
  · exact ae_iff.mpr (measure_mono_null (fun ω h => by_contra (fun hn => h (hs ω hn))) hz)

def peakTime (ha : a ∈ Ioo (0:ℝ) 2) := (measurable_choice A ha).choose

theorem peakTime_meas (ha : a ∈ Ioo (0:ℝ) 2) : Measurable (peakTime A ha) :=
  (measurable_choice A ha).choose_spec.1

theorem peakTime_spec (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ ω ∂freeSource, ∀ s, topAt a (path A ω) s ↔ s = peakTime A ha ω := by
  filter_upwards [(measurable_choice A ha).choose_spec.2,no_tie A a] with ω h e s
  exact ⟨fun hs => e s _ hs h,fun hs => hs.symm ▸ (show topAt a (path A ω)
    (peakTime A ha ω) from h)⟩

end DiskDet.DiameterGreen.Grid
