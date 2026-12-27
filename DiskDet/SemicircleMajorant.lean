import DiskDet.SemicircleUnequal

/-! # An integrable bound uniform in both semicircle radii -/
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding Barrier
local notation "Ω" => FreeSample
local notation "Pairs" => ℝ × ℝ
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 100000

variable (B : SmoothBasis) {a b r s x y C : ℝ} {k l : ℕ}

theorem distance_shell {d : ℝ} (hd : 0 < d) (h : d ≤ delta l) :
    ∃ k, l ≤ k ∧ d ≤ delta k ∧ delta (k+1) ≤ d := by
  have hn : Tendsto (fun n => -scale n) atTop atBot := by
    refine Filter.tendsto_atBot.mpr fun b => ?_
    filter_upwards [Filter.tendsto_atTop.mp scale_top (-b)] with n hn
    linarith
  have hδ : Tendsto delta atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hn
  obtain ⟨N,hN,hNl⟩ := ((hδ.eventually (gt_mem_nhds hd)).and
    (eventually_ge_atTop l)).exists
  let p := fun j => d ≤ delta j
  let k := Nat.findGreatest p N
  have hk : d ≤ delta k := Nat.findGreatest_spec (P := p) hNl h
  have hkn : k < N := lt_of_le_of_ne (Nat.findGreatest_le _) (by
    intro he
    rw [he] at hk
    exact hN.not_ge hk)
  exact ⟨k,Nat.le_findGreatest hNl h,hk,
    le_of_not_ge (Nat.findGreatest_is_greatest (P := p) (show k < k+1 by omega)
      (show k+1 ≤ N by omega))⟩

def retainedKernel (B : SmoothBasis) (a b r s : ℝ) (l : ℕ) (p : Pairs) :=
  ∫⁻ ω, retained B a b r l (p.1,ω) * retained B a b s l (p.2,ω) ∂freeSource

theorem retained_unrestricted (hr : 0 < r) (hs : 0 < s) (a b x y : ℝ) (l : ℕ) :
    retainedKernel B a b r s l (x,y) ≤ ENNReal.ofReal (exponential a (fullPair hr hs) (x,y)) := by
  have hi := Integrable.of_integral_ne_zero
    ((fullDensity_pair B x y hr hs a).trans_ne (exp_ne_zero _))
  have hp (ω : Ω) : 0 ≤ fullDensity B a r (x,ω) * fullDensity B a s (y,ω) :=
    (mul_pos (fullDensity_pos B _ _ _) (fullDensity_pos B _ _ _)).le
  rw [← fullDensity_pair B x y hr hs a,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [ENNReal.ofReal_mul (fullDensity_pos B _ _ _).le,
    ← retained_add B a b r l,← retained_add B a b s l]
  exact mul_le_mul' (le_add_right le_rfl) (le_add_right le_rfl)

def retainedMajor (a b C : ℝ) (l : ℕ) (p : Pairs) :=
  exp (a^2/4 * (2 * scale l + (6 + 4*C + traceConst^2))) +
  exp (a^2/4 * (6 + 4*C + traceConst^2 + 4*log 5)) * |p.1-p.2| ^ (-rate a b)

local instance (C : ℝ) : IsFiniteMeasure (area C) := by unfold area; infer_instance

theorem retainedMajor_integrable (hC : 0 ≤ C) (hab : rate a b < 1) (l : ℕ) :
    Integrable (retainedMajor a b C l) (area C) :=
  (integrable_const _).add ((energy hC (show -1 < -rate a b by linarith)).const_mul _)

theorem retained_ordered (ha : 0 < a) (hb : a < b)
    (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r) (hrl : r ≤ delta l)
    (hx : |x| ≤ C) (hy : |y| ≤ C) (hne : x ≠ y) :
    retainedKernel B a b r s l (x,y) ≤ ENNReal.ofReal (retainedMajor a b C l (x,y)) := by
  by_cases h : |x-y| ≤ delta l
  · obtain ⟨k,hl,hk,hk'⟩ := distance_shell (lt_max_of_lt_left hr) (max_le hrl h)
    obtain ⟨hrk,hd⟩ := max_le_iff.mp hk
    apply (retained_two_shell B ha b hr hs hsr hl hx hy hrk hd hk').trans
    apply ENNReal.ofReal_le_ofReal
    unfold retainedMajor
    refine le_add_of_nonneg_of_le (exp_pos _).le ?_
    dsimp only
    have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hl' := log_le_log hp hd
    rw [delta,log_exp] at hl'
    have hn : 0 ≤ rate a b := by unfold rate; nlinarith
    rw [Real.rpow_def_of_pos hp,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hl' hn]
  · apply (retained_unrestricted B hr hs a b x y l).trans
    apply ENNReal.ofReal_le_ofReal
    unfold retainedMajor exponential
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _))
    refine exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (two_shell_upper hr hs hsr hrl hx hy ?_) (by positivity))
    exact (delta_anti (Nat.le_succ l)).trans ((le_of_not_ge h).trans (le_max_right _ _))

theorem retained_bound (ha : 0 < a) (hb : a < b)
    (hr : 0 < r) (hs : 0 < s) (hrl : r ≤ delta l) (hsl : s ≤ delta l) (C : ℝ) :
    ∀ᵐ p ∂area C, retainedKernel B a b r s l p ≤ ENNReal.ofReal (retainedMajor a b C l p) := by
  filter_upwards [good_pair C] with p hp
  rcases le_total s r with h|h
  · exact retained_ordered B ha hb hr hs h hrl hp.1 hp.2.1 hp.2.2
  · have hb' := retained_ordered B ha hb hs hr h hsl hp.2.1 hp.1 hp.2.2.symm
    simpa only [retainedKernel,retainedMajor,abs_sub_comm p.2 p.1,
      mul_comm (retained B a b s l (p.2,_))] using hb'

end DiskDet.Semicircle
end
