import DiskDet.SemicircleArclength
import DiskDet.RadialVersionChoice

/-! # Identification with the constructed radial circle chaos

For tests supported inside a compact portion of the Cayley chart, the
harmonic semicircle regularization has the same limit as the original
random measure on the boundary. All approximations use the original
Gaussian coefficients. -/
open MeasureTheory Real Filter Topology Set
noncomputable section
namespace DiskDet.Semicircle
open Sobolev.Chart UniformEmbedding
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 100000

variable {a R : ℝ} {g : Boundary → ℝ}

def circleTest (ha : a ∈ Ioo (0:ℝ) 2) (g : Boundary → ℝ) (ω : ℕ → ℝ) :=
  ∫ z, g z ∂(Barrier.Shift.circle ha ω : Measure Boundary)

theorem radial_test_ae (hg : Continuous g) (hR : 0 ≤ R) (hs : LocalTest g R)
    (a : ℝ) (n : ℕ) :
    ⇑(radialMass a R (pullTest g) (Barrier.R n)) =ᵐ[Pstd] fun ω =>
      ∫ z, g z ∂(Barrier.approx a n ω : Measure Boundary) := by
  refine (tested_radial a R (pullTest_cont hg) (Barrier.Rpos n) (Barrier.Rlt n)).trans ?_
  exact ae_of_all _ fun ω => radial_test hg hR hs a (Barrier.Rpos n) (Barrier.Rlt n) ω

theorem identify_limit (ha : a ∈ Ioo (0:ℝ) 2)
    (hg : Continuous g) (hR : 0 ≤ R) (hs : LocalTest g R) {L : H}
    (hl : Tendsto (fun n => radialMass a R (pullTest g) (Barrier.R n)) atTop (𝓝 L)) :
    ⇑L =ᵐ[Pstd] circleTest ha g := by
  obtain ⟨s,hsm,hm⟩ := Barrier.Shift.circle_subseq ha
  obtain ⟨t,ht,he⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hl.comp hsm.tendsto_atTop)).exists_seq_tendsto_ae
  have hrad := ae_all_iff.mpr (radial_test_ae hg hR hs a)
  filter_upwards [hm,he,hrad] with ω hw hw' hx
  let G : BoundedContinuousFunction Boundary ℝ := BoundedContinuousFunction.mkOfCompact ⟨g,hg⟩
  have hw'' := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hw G).comp ht.tendsto_atTop
  apply tendsto_nhds_unique hw'
  exact hw''.congr' (Eventually.of_forall fun n => (hx (s (t n))).symm)

theorem circle_limit_L2 (ha : a ∈ Ioo (0:ℝ) 2) (ha' : a^2 < 2)
    (hg : Continuous g) (hR : 0 ≤ R) (hs : LocalTest g R) :
    ∃ L : H, ⇑L =ᵐ[Pstd] circleTest ha g ∧ ‖L‖^2 = testEnergy a R (pullTest g) ∧
      ∀ u : ℕ → ℝ, (∀ n, 0 < u n) → Tendsto u atTop (𝓝[>] 0) →
        Tendsto (fun n => semiMass a R (pullTest g) (u n)) atTop (𝓝 L) := by
  obtain ⟨L,he,hv,hu⟩ := common_limit (pullTest_cont hg) hR ha'
  have hv' : Tendsto Barrier.R atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨Barrier.R_top,Eventually.of_forall fun n => Barrier.Rlt n⟩
  exact ⟨L,identify_limit ha hg hR hs (hv _ hv'),he,hu⟩

theorem circleTest_moment (ha : a ∈ Ioo (0:ℝ) 2) (ha' : a^2 < 2)
    (hg : Continuous g) (hR : 0 ≤ R) (hs : LocalTest g R) :
    MemLp (circleTest ha g) 2 Pstd ∧
    (∫ ω, circleTest ha g ω ^ 2 ∂Pstd) = testEnergy a R (pullTest g) := by
  obtain ⟨L,hl,he,_⟩ := circle_limit_L2 ha ha' hg hR hs
  refine ⟨(Lp.memLp L).ae_eq hl,?_⟩
  rw [← he,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hl] with ω hw
  rw [hw]
  simp [RCLike.inner_apply,sq]

/-- The harmonic semicircle integral, with normalized arclength, converges
in mean square to the integral against the existing radial circle chaos. -/
theorem semicircle_circle_mse (ha : a ∈ Ioo (0:ℝ) 2) (ha' : a^2 < 2)
    (hg : Continuous g) (hR : 0 ≤ R) (hs : LocalTest g R) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝[>] 0)) :
    Tendsto (fun n => ∫ ω, ((∫ x, pullTest g x * sampleDensity a (u n) (x,ω) ∂segment R)
      - circleTest ha g ω)^2 ∂Pstd) atTop (𝓝 0) := by
  obtain ⟨L,hl,_,ht⟩ := circle_limit_L2 ha ha' hg hR hs
  let w := fun n => if 0 < u n then u n else 1
  have hw : w =ᶠ[atTop] u := by
    filter_upwards [small hu] with n hn
    exact if_pos hn.1
  have hp (n : ℕ) : 0 < w n := by unfold w; split <;> positivity
  have hd := (tendsto_iff_dist_tendsto_zero.mp (ht w hp (hu.congr' hw.symm))).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hd
  apply hd.congr'
  filter_upwards [hw] with n hn
  rw [← hn,← mse_eq _ L (tested_semi a R (pullTest_cont hg) (hp n))]
  apply integral_congr_ae
  filter_upwards [hl] with ω he
  rw [he]


def pole : Boundary := ⟨1,norm_one⟩

theorem pole_eq : turn π = pole := by
  apply Subtype.ext
  simp [turn,pole,Circle.coe_exp,Complex.exp_pi_mul_I]

theorem eventually_local (hg : ∀ᶠ z in 𝓝 pole, g z = 0) :
    ∀ᶠ R in atTop, LocalTest g R := by
  have he : turn (-π) = pole := by
    have h := turn_periodic (-π)
    rw [show -π+2*π=π by ring,pole_eq] at h
    exact h.symm
  have h₁ := turn_cont.continuousAt (x := π)
  have h₂ := turn_cont.continuousAt (x := -π)
  rw [ContinuousAt,pole_eq] at h₁
  rw [ContinuousAt,he] at h₂
  obtain ⟨d,hd,hh⟩ := Metric.eventually_nhds_iff.mp (h₁.eventually hg)
  obtain ⟨e,he',hk⟩ := Metric.eventually_nhds_iff.mp (h₂.eventually hg)
  have ha : Tendsto angle atTop (𝓝 π) := by
    have ht := (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.const_mul 2
    rwa [show 2 * (π / 2) = π by ring] at ht
  filter_upwards [ha.eventually (lt_mem_nhds (by linarith : π-d < π)),
    ha.eventually (lt_mem_nhds (by linarith : π-e < π))] with R hr hr'
  intro t h h'
  obtain ⟨hl,hu⟩ := abs_le.mp h'
  rcases le_total 0 t with hpos|hneg
  · rw [abs_of_nonneg hpos] at h
    apply hh
    rw [Real.dist_eq,abs_of_nonpos (by linarith : t-π ≤ 0)]
    linarith
  · rw [abs_of_nonpos hneg] at h
    apply hk
    rw [Real.dist_eq,abs_of_nonneg (by linarith : 0 ≤ t - -π)]
    linarith

/-- Every continuous boundary test vanishing near the missing point has
this limit in every sufficiently large compact portion of the real chart. -/
theorem local_circle_limit (ha : a ∈ Ioo (0:ℝ) 2) (ha' : a^2 < 2)
    (hg : Continuous g) (hp : ∀ᶠ z in 𝓝 pole, g z = 0) :
    ∀ᶠ R in atTop, ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) →
      Tendsto (fun n => ∫ ω, ((∫ x, pullTest g x * sampleDensity a (u n) (x,ω) ∂segment R)
        - circleTest ha g ω)^2 ∂Pstd) atTop (𝓝 0) := by
  filter_upwards [eventually_local hp,eventually_ge_atTop (0:ℝ)] with R hr hR
  exact fun _ hu => semicircle_circle_mse ha ha' hg hR hr hu

end DiskDet.Semicircle
end
