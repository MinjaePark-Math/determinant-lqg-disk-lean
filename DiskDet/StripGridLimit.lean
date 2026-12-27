import DiskDet.StripGridPeak

/-! Grid maximizers converge to the unique maximum, including exact treatment of the endpoints of the unit window. -/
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

namespace Contest
variable {H : ℝ → ℝ} {i j : ℤ} {n : ℕ} {T R : ℝ}


theorem tick_floor (T : ℝ) :
    Tendsto (fun n : ℕ => tick n ⌊T * ((n:ℝ)+1)⌋) atTop (𝓝 T) := by
  have hl : Tendsto (fun n : ℕ => T - 1 / ((n:ℝ)+1)) atTop (𝓝 T) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := T)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro n
    have hp : 0 < (n:ℝ)+1 := by positivity
    change T - 1 / ((n:ℝ)+1) ≤ tick n ⌊T * ((n:ℝ)+1)⌋
    rw [tick,le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith [Int.lt_floor_add_one (T*((n:ℝ)+1))]
  intro n
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (Int.floor_le _)

theorem winners_tend (hc : Continuous H) (hh : ∀ t, R < |t| → H t < H 0)
    (hu : ∀ t, H T ≤ H t → t = T) {p : ℕ → ℤ} (hp : ∀ n, Wins H n (p n)) :
    Tendsto (fun n => tick n (p n)) atTop (𝓝 T) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := Icc (-R) R ∩ {x : ℝ | ε ≤ dist x T}
  have hk : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hb (n) : tick n (p n) ∈ Icc (-R) R := abs_le.mp ((hp n).bound hh)
  by_cases h : K.Nonempty
  · obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn h hc.continuousOn
    have hx' : H x < H T := lt_of_not_ge fun he =>
      hε.not_ge (by simpa [hu x he] using (show ε ≤ dist x T from hx.2))
    filter_upwards [((hc.tendsto T).comp (tick_floor T)).eventually_const_lt hx'] with n hn
    exact lt_of_not_ge fun h' => hn.not_ge (((hp n).1 _).trans
      (hm (show tick n (p n) ∈ K from ⟨hb n,h'⟩)))
  exact Eventually.of_forall fun n => lt_of_not_ge fun h' => h ⟨_,hb n,h'⟩

theorem window_eventually (hu : ∀ t, H T ≤ H t → t = T) {p : ℕ → ℤ}
    (hp : ∀ n, Wins H n (p n)) (ht : Tendsto (fun n => tick n (p n)) atTop (𝓝 T)) :
    ∀ᶠ n in atTop, p n ∈ places n ↔ T ∈ Icc (0:ℝ) 1 := by
  by_cases he : T ∈ Icc (0:ℝ) 1
  · have he' (n : ℕ) (i : ℤ) (hi : tick n i = T) : p n ∈ places n := by
      have h := (hp n).1 i
      rw [hi] at h
      exact at_window.mpr ((hu _ h).symm ▸ he)
    rcases he.1.eq_or_lt with e|h
    · exact Eventually.of_forall fun n => iff_of_true (he' n 0 ((tick_zero n).trans e)) he
    rcases he.2.eq_or_lt with e|k
    · exact Eventually.of_forall fun n => iff_of_true (he' n _ ((tick_one n).trans e.symm)) he
    filter_upwards [ht.eventually_const_lt h,ht.eventually_lt_const k] with n h₁ h₂
    exact iff_of_true (at_window.mpr ⟨h₁.le,h₂.le⟩) he
  filter_upwards [ht.eventually (isClosed_Icc.isOpen_compl.mem_nhds he)] with n hn
  exact iff_of_false (mt at_window.mp hn) he

end Contest
end DiskDet.DiameterGreen.Grid
