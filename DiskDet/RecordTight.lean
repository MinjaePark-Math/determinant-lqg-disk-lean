import DiskDet.RecordCosh
import DiskDet.TightCompactness

/-! # Tightness of the joint Fourier coordinates and length records -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

open DiskDet.WeakCompactness

def large (j : ℕ) (R : ℝ) : Set Record :=
  {w | ENNReal.ofReal R ≤ ENNReal.ofReal ((coeff j w)^2)}

theorem coord_control {β : ℕ → ℝ} (h : ∀ n, β n ∈ Ioo (0:ℝ) 2)
    (hl : Tendsto β atTop (𝓝 2)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ n j, (radialRecord (h n)).toMeasure (large j R) ≤ ε := by
  obtain ⟨U,hU⟩ := (cost_limit hl).bddAbove_range
  let T : ℝ≥0∞ := 2 * ENNReal.ofReal (Real.exp U)
  have ht : T ≠ ⊤ := by unfold T; finiteness
  have hfin : T / ε ≠ ⊤ := ENNReal.div_ne_top ht hε.ne'
  obtain ⟨R,hR,hR'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ENNReal.tendsto_ofReal_atTop.eventually (lt_mem_nhds hfin.lt_top))).exists
  have hp := (ENNReal.ofReal_pos.mpr hR).ne'
  refine ⟨R,hR,fun n j => ?_⟩
  have hm : Measurable (fun w : Record => ENNReal.ofReal ((coeff j w)^2)) :=
    ((measurable_coeff j).pow_const 2).ennreal_ofReal
  apply (meas_ge_le_lintegral_div hm.aemeasurable hp ENNReal.ofReal_ne_top).trans
  rw [ENNReal.div_le_iff hp ENNReal.ofReal_ne_top]
  apply (coeff_square (h n) j).trans
  have hT : T ≤ ENNReal.ofReal R * ε :=
    (ENNReal.div_le_iff_le_mul (Or.inl hε.ne') (Or.inr hp)).mp
      (le_of_lt hR')
  rw [mul_comm ε]
  exact le_trans (mul_le_mul_left' (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (hU (mem_range_self n)))) 2) hT

theorem radial_tight {β : ℕ → ℝ} (h : ∀ n, β n ∈ Ioo (0:ℝ) 2)
    (hl : Tendsto β atTop (𝓝 2)) :
    IsTightMeasureSet (range fun n => (radialRecord (h n)).toMeasure) := by
  letI : CompactSpace (ProbabilityMeasure Boundary) := probability_compact
  apply IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨δ,hδ,hs⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose R hR hc using fun j => coord_control h hl (hδ j)
  let c := fun j => Real.sqrt (R j)
  let K := Icc (-c) c ×ˢ (univ : Set (ProbabilityMeasure Boundary))
  refine ⟨K,isCompact_Icc.prod isCompact_univ,?_⟩
  rintro _ ⟨n,rfl⟩
  have hsub : Kᶜ ⊆ ⋃ j, large j (R j) := by
    intro w hw
    by_contra hn
    apply hw
    have hb (j : ℕ) : |w.1 j| ≤ c j := by
      have hn' : ¬ ENNReal.ofReal (R j) ≤ ENNReal.ofReal ((w.1 j)^2) :=
        fun he => hn (mem_iUnion.mpr ⟨j,he⟩)
      have he := lt_of_not_ge hn'
      have hd : (w.1 j)^2 ≤ R j := ((ENNReal.ofReal_lt_ofReal_iff (hR j)).mp he).le
      simpa [c,Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hd
    exact ⟨⟨fun j => (abs_le.mp (hb j)).1,fun j => (abs_le.mp (hb j)).2⟩,mem_univ _⟩
  exact (measure_mono hsub).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum fun j => hc j n j).trans hs.le))

end DiskDet.Sobolev.Change

