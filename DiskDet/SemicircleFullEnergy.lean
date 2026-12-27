import DiskDet.SemicircleDecay
import DiskDet.SemicircleMass

/-! # The exponential of the actual full semicircle covariance

The Dirichlet covariance is uniformly bounded and tends to zero in
spatial L². Thus every sequence has a subsequence to which the
integrable harmonic majorant applies after a fixed constant factor.
-/
open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace
noncomputable section
namespace DiskDet.Semicircle
open Sobolev
local notation "P" => ℝ × ℝ
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 100000

variable {r s a R : ℝ} (hr : 0 < r) (hs : 0 < s)

def fullPair {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (z : P) :=
  dirPair hr hs z + harmonicPair r s z

theorem fullPair_eq (B : SmoothBasis) (z : P) :
    fullPair hr hs z = ProbabilityTheory.covariance
      (fullMean B z.1 r) (fullMean B z.2 s) freeSource :=
  (full_covariance B z.1 hr z.2 hs).symm

theorem fullPair_meas : Measurable (fullPair hr hs) :=
  (dirPair_meas hr hs).add (harmonicPair_cont hr hs).measurable

theorem major_full (hr' : r ≤ 1) (hs' : s ≤ 1) (a R : ℝ) :
    ∀ᵐ z ∂area R, ‖exponential a (fullPair hr hs) z‖ ≤
      exp (a^2/4 * traceConst^2) * majorant a R z := by
  filter_upwards [good_pair R] with z hz
  have hk : harmonicPair r s z ≤ traceK z.1 z.2 + 4 :=
    (harmonic_upper z.1 z.2 hr hs).trans ((paired_upper_trace hr hs hz.2.2).trans
      (by linarith))
  have hb := (le_abs_self _).trans (dirPair_bound hr hs z)
  have hl := exponential_le hz.1 hz.2.1 hz.2.2 hk a
  rw [exponential,fullPair,mul_add,exp_add,norm_mul,norm_eq_abs,abs_of_pos (exp_pos _)]
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb (by positivity))) hl
    (norm_nonneg _) (exp_pos _).le

variable {u v : ℕ → ℝ}

theorem fullPair_L1 (hR : 0 ≤ R) (ha : a^2 < 2) (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (ht : Tendsto u atTop (𝓝[>] 0)) (ht' : Tendsto v atTop (𝓝[>] 0)) :
    ConvergesL1 a R (fun n => fullPair (hu n) (hv n)) := by
  let K := fun n => fullPair (hu n) (hv n)
  let M := fun z => exp (a^2/4 * traceConst^2) * majorant a R z
  have hi : Integrable M (area R) :=
    ((energy hR (show -1 < -(a^2/2) by linarith)).const_mul _).const_mul _
  have he (n) : Measurable (exponential a (K n)) :=
    (measurable_const.mul (fullPair_meas (hu n) (hv n))).exp
  have hb : ∀ᶠ n in atTop, ∀ᵐ z ∂area R, ‖exponential a (K n) z‖ ≤ M z := by
    filter_upwards [small ht,small ht'] with n hr hs
    exact major_full (hu n) (hv n) hr.2 hs.2 a R
  have hj := (harmonic_L1 hR ha ht ht' hu hv).1
  refine ⟨hj,hb.mono (fun n hn => hi.mono' (he n).aestronglyMeasurable hn),?_⟩
  let L := fun n => ∫ z, ‖exponential a (K n) z - exponential a boundaryK z‖ ∂area R
  change Tendsto L atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra! h
  choose m hm hm' using h
  have hmt := tendsto_atTop_mono hm tendsto_id
  obtain ⟨k,hk,hk'⟩ := dirPair_subseq R (u := u ∘ m) (v := v ∘ m)
    (fun n => hu (m n)) (fun n => hv (m n)) (ht.comp hmt)
  have hmk := hmt.comp hk.tendsto_atTop
  have hlim : Tendsto (fun i => L (m (k i))) atTop (𝓝 0) := by
    have hzero : (𝓝 (0:ℝ)) = 𝓝 (∫ _ : P, (0:ℝ) ∂(area R)) := by simp
    rw [hzero]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => M z + ‖exponential a boundaryK z‖)
      (Eventually.of_forall fun n => ((he _).aestronglyMeasurable.sub hj.1).norm) ?_
      (hi.add hj.norm) ?_
    · filter_upwards [hmk.eventually hb] with i hi'
      filter_upwards [hi'] with z hz
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add hz le_rfl)
    · filter_upwards [hk',good_pair R] with z hz hgood
      have ht₁ : Tendsto (fun i => K (m (k i)) z) atTop (𝓝 (boundaryK z)) := by
        have h := hz.add ((harmonic_limit ht ht' hgood.2.2).comp hmk)
        rw [zero_add] at h
        exact h
      have ht₂ : Tendsto (fun i => exponential a (K (m (k i))) z)
          atTop (𝓝 (exponential a boundaryK z)) :=
        (tendsto_const_nhds.mul ht₁).rexp
      simpa only [sub_self,norm_zero] using
        (ht₂.sub (tendsto_const_nhds (x := exponential a boundaryK z))).norm
  obtain ⟨i,hi'⟩ := (hlim.eventually (Metric.ball_mem_nhds _ hε)).exists
  exact (not_lt.mpr (hm' (k i))) hi'

theorem full_energy_limit (hR : 0 ≤ R) (ha : a^2 < 2)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (ht : Tendsto u atTop (𝓝[>] 0)) (ht' : Tendsto v atTop (𝓝[>] 0)) (B : SmoothBasis) :
    Tendsto (fun n => ∫ z, weight f z * exponential a (fun p =>
      ProbabilityTheory.covariance (fullMean B p.1 (u n)) (fullMean B p.2 (v n)) freeSource) z
        ∂area R) atTop (𝓝 (testEnergy a R f)) := by
  have h := weighted_limit hf (fullPair_L1 hR ha hu hv ht ht')
  simp_rw [show ∀ n, fullPair (hu n) (hv n) = _ from
    fun n => funext (fullPair_eq (hu n) (hv n) B)] at h
  exact h

end DiskDet.Semicircle
end
