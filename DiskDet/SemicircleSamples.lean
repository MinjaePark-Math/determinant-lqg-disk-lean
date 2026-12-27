import DiskDet.SemicircleMass
import DiskDet.FourierWeights

/-! # Realization of the harmonic comparison by sample integrals

The Fourier series is the same one used to define the radial measures.
The use of L² representatives does not require a common exceptional set
for all points of a continuum. We pass to integrals using Fubini. -/
open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace
noncomputable section
namespace DiskDet.Semicircle
open HarmonicMass Sobolev.Chart
local notation "Ω" => ℕ → ℝ
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
set_option maxHeartbeats 230000
set_option synthInstance.maxHeartbeats 120000
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

theorem sample_integral {μ : Measure ℝ} [IsFiniteMeasure μ] {Y : ℝ → H}
    {m : ℝ × (Ω) → ℝ} (hi : Integrable Y μ) (hm : Measurable m)
    (he : ∀ᵐ x ∂μ, ⇑(Y x) =ᵐ[Pstd] fun ω => m (x,ω)) :
    ⇑(∫ x, Y x ∂μ) =ᵐ[Pstd] fun ω => ∫ x, m (x,ω) ∂μ := by
  have hj : Integrable m (μ.prod Pstd) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    constructor
    · filter_upwards [he] with x hx
      exact ((Lp.memLp (Y x)).integrable (by norm_num)).congr hx
    · apply hi.norm.mono' (hm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      filter_upwards [he] with x hx
      rw [Real.norm_of_nonneg (integral_nonneg (fun ω => norm_nonneg _))]
      have hh : (∫ ω, ‖m (x,ω)‖ ∂Pstd) = ∫ ω, ‖Y x ω‖ ∂Pstd :=
        integral_congr_ae (hx.symm.mono fun ω hw => congrArg norm hw)
      rw [hh,integral_norm_eq_lintegral_enorm (Lp.memLp (Y x)).1,
        ← eLpNorm_one_eq_lintegral_enorm,Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp (Y x)).2.ne
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.memLp (Y x)).1)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ => ((Lp.memLp _).integrable (by norm_num)).integrableOn)
    (fun s _ _ => hj.integral_prod_right.integrableOn) ?_
  intro s hs hs'
  let v : H := indicatorConstLp 2 hs hs'.ne (1:ℝ)
  have hv (U : H) : ⟪v,U⟫_ℝ = ∫ ω in s, U ω ∂Pstd := by
    simpa [v,RCLike.inner_apply] using L2.inner_indicatorConstLp_eq_setIntegral_inner
      ℝ U hs 1 hs'.ne
  have hv' : ⟪v,∫ x, Y x ∂μ⟫_ℝ = ∫ x, ⟪v,Y x⟫_ℝ ∂μ :=
    ((innerSL ℝ v).integral_comp_comm hi).symm
  have hsub : μ.prod ((Pstd).restrict s) ≤ μ.prod Pstd := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := μ) (ν := Pstd) univ s).le.trans Measure.restrict_le_self
  rw [← hv,hv',← integral_integral_swap (f := fun x ω => m (x,ω)) (hj.mono_measure hsub)]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hv]
  exact integral_congr_ae (ae_restrict_of_ae hx)

def edge (x : ℝ) : UniformEmbedding.Boundary := ⟨chart x,chart_real x⟩

theorem edge_cont : Continuous edge := by
  apply continuous_induced_rng.mpr
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (chart_cont (z := x) (by simp)).comp (f := Complex.ofReal) Complex.continuous_ofReal.continuousAt

variable {s r : ℝ} {f : ℝ → ℝ}

theorem radial_density_ae (a x : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ⇑(wickL2 a (radialVector r x)) =ᵐ[Pstd] fun ω => density a r ω (edge x) := by
  have hz : ‖(r:ℂ) * chart x‖ < 1 := by rwa [radial_norm x hr.le]
  have hv := radial_variance hr hr' (time_spec hr hr').2 (edge x)
  rw [radialPoint_eq hr hr'] at hv
  have hn : ‖radialVector r x‖^2 = 2 * timeAt r :=
    (real_inner_self_eq_norm_sq _).symm.trans ((pointL2_inner hz hz).trans hv)
  filter_upwards [wickL2_ae (radial_space x hr.le hr') a,field_ae_pointL2 hz,clean_ae]
    with ω hw he hc
  rw [hw,wickValue,hn,density,UniformEmbedding.weight,Sobolev.Chart.fourier,hc,radialPoint_eq hr hr']
  change exp (a / 2 * pointL2 ((r:ℂ)*chart x) ω - _) = exp (a / 2 * field ω ((r:ℂ)*chart x) - _)
  rw [he]
  congr 1
  ring

theorem measurable_edge_density (a : ℝ) (hr : 0 < r) (hr' : r < 1) :
    Measurable (fun p : ℝ × (Ω) => density a r p.2 (edge p.1)) := by
  have ht : Measurable (fun p : ℝ × (Ω) => (p.2,edge p.1)) :=
    measurable_snd.prodMk (edge_cont.measurable.comp measurable_fst)
  have hm := (measurable_density a hr hr').comp ht
  simp only [Function.comp_def,Function.uncurry] at hm
  exact hm

theorem tested_radial (a R : ℝ) (hf : Continuous f) (hr : 0 < r) (hr' : r < 1) :
    ⇑(radialMass a R f r) =ᵐ[Pstd] fun ω =>
      ∫ x, f x * density a r ω (edge x) ∂segment R := by
  have hm : Measurable (fun p : ℝ × (Ω) => f p.1 * density a r p.2 (edge p.1)) :=
    (hf.measurable.comp measurable_fst).mul (measurable_edge_density a hr hr')
  have hi := obs_int hf (radial_cont hr.le hr') (fun x => radial_space x hr.le hr') a R
  have h (x : ℝ) : ⇑(observable a f (radialVector r) x) =ᵐ[Pstd]
      fun ω => f x * density a r ω (edge x) :=
    (Lp.coeFn_smul (f x) (wickL2 a (radialVector r x))).trans
      ((radial_density_ae a x hr hr').mono fun ω hw => congrArg (fun t => f x * t) hw)
  unfold radialMass mass
  exact sample_integral (m := fun p => f p.1 * density a r p.2 (edge p.1)) hi hm
    (ae_of_all _ h)


/- Only the open arc is used. Outside that interval evaluate at the disk center. -/
open Classical in
def openArc (x s θ : ℝ) : ℂ :=
  if θ ∈ Ioo 0 π then chart (circleMap x s θ) else 0

theorem openArc_in (x : ℝ) (hs : 0 < s) (θ : ℝ) : ‖openArc x s θ‖ < 1 := by
  unfold openArc
  split
  next h => exact chart_lt (arch_pos x hs h)
  next => simp

theorem openArc_meas (s : ℝ) :
    Measurable (fun p : ℝ × ℝ => openArc p.1 s p.2) := by
  unfold openArc
  apply Measurable.ite (measurable_snd measurableSet_Ioo) _ measurable_const
  have hc : Measurable (fun p : ℝ × ℝ => circleMap p.1 s p.2) :=
    (show Continuous (fun p : ℝ × ℝ => circleMap p.1 s p.2) by unfold circleMap; fun_prop).measurable
  exact (hc.sub measurable_const).div (hc.add measurable_const)

def angular (s : ℝ) (p : ℝ × (Ω)) (θ : ℝ) :=
  field (clean p.2) (openArc p.1 s θ)

theorem measurable_angular (hs : 0 < s) :
    Measurable (Function.uncurry (angular s)) := by
  let F := fun (n : ℕ) (p : (ℝ × (Ω)) × ℝ) =>
    ∑ j ∈ Finset.range n, clean p.1.2 j * mode j (openArc p.1.1 s p.2)
  have hm (n) : Measurable (F n) := by
    apply Finset.measurable_sum
    intro j _
    exact ((measurable_pi_apply j).comp
      (measurable_clean.comp (measurable_snd.comp measurable_fst))).mul
      ((continuous_mode j).measurable.comp ((openArc_meas s).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  apply measurable_of_tendsto_metrizable' atTop hm
  apply tendsto_pi_nhds.mpr
  intro p
  exact ((field_locally (clean_weight p.1.2)).hasSum
    (mem_ball_zero_iff.mpr (openArc_in p.1.1 hs p.2))).tendsto_sum_nat

def sampleMean (s : ℝ) (p : ℝ × (Ω)) : ℝ := π⁻¹ * ∫ θ in Ioo 0 π, angular s p θ

theorem measurable_sampleMean (hs : 0 < s) : Measurable (sampleMean s) :=
  measurable_const.mul
    ((measurable_angular hs).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioo 0 π))).measurable

theorem sampleMean_ae (x : ℝ) (hs : 0 < s) :
    ⇑(meanVector x s) =ᵐ[Pstd] fun ω => sampleMean s (x,ω) := by
  have ht : Measurable (fun p : ℝ × (Ω) => ((x,p.2),p.1)) :=
    (measurable_const.prodMk measurable_snd).prodMk measurable_fst
  have hm := (measurable_angular hs).comp ht
  have hv := sample_integral (m := fun p => angular s (x,p.2) p.1)
    (arcVector_integrable x hs) hm (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    filter_upwards [field_ae_pointL2 (chart_lt (arch_pos x hs hθ)),clean_ae] with ω he hc
    simp only [angular,openArc,if_pos hθ,hc,arcVector,he])
  filter_upwards [Lp.coeFn_smul π⁻¹ (∫ θ in Ioo 0 π, arcVector x s θ),hv] with ω he hw
  simp only [meanVector,he,Pi.smul_apply,smul_eq_mul,hw,sampleMean]

def sampleDensity (a s : ℝ) (p : ℝ × (Ω)) :=
  exp (a / 2 * sampleMean s p - a^2 / 8 * ‖meanVector p.1 s‖^2)

theorem measurable_sampleDensity (a : ℝ) (hs : 0 < s) : Measurable (sampleDensity a s) :=
  ((measurable_const.mul (measurable_sampleMean hs)).sub
    (measurable_const.mul (((mean_cont hs).norm.measurable.comp measurable_fst).pow_const 2))).exp

theorem tested_semi (a R : ℝ) (hf : Continuous f) (hs : 0 < s) :
    ⇑(semiMass a R f s) =ᵐ[Pstd] fun ω =>
      ∫ x, f x * sampleDensity a s (x,ω) ∂segment R := by
  have hm : Measurable (fun p : ℝ × (Ω) => f p.1 * sampleDensity a s p) :=
    (hf.measurable.comp measurable_fst).mul (measurable_sampleDensity a hs)
  have hi := obs_int hf (mean_cont hs) (fun x => mean_mem x hs) a R
  have h (x : ℝ) : ⇑(observable a f (fun y => meanVector y s) x) =ᵐ[Pstd]
      fun ω => f x * sampleDensity a s (x,ω) := by
    refine (Lp.coeFn_smul (f x) (wickL2 a (meanVector x s))).trans ?_
    filter_upwards [wickL2_ae (mean_mem x hs) a,sampleMean_ae x hs] with ω hw hv
    simp only [Pi.smul_apply,smul_eq_mul,hw,wickValue,hv,sampleDensity]
  unfold semiMass mass
  exact sample_integral (m := fun p => f p.1 * sampleDensity a s p) hi hm (ae_of_all _ h)


/-- Mean square error of a sample integral expressed in terms of its
representative in probability L². -/
theorem mse_eq (X Y : H) {g : (Ω) → ℝ} (he : ⇑X =ᵐ[Pstd] g) :
    (∫ ω, (g ω - Y ω)^2 ∂Pstd) = dist X Y ^ 2 := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he,Lp.coeFn_sub X Y] with ω hx hw
  rw [hw,Pi.sub_apply,hx]
  simp [RCLike.inner_apply,sq]

/-- On compact intervals in real coordinates, the two integrals formed
from the very same Fourier series approach a common random variable.
The semicircle integrand uses only the harmonic part of the field. -/
theorem sample_limit {a R : ℝ} (hf : Continuous f) (hR : 0 ≤ R) (ha : a^2 < 2) :
    ∃ L : H, ‖L‖^2 = testEnergy a R f ∧
      (∀ v : ℕ → ℝ, Tendsto v atTop (𝓝[<] 1) →
        Tendsto (fun n => ∫ ω, ((∫ x, f x * density a (v n) ω (edge x) ∂segment R)
          - L ω)^2 ∂Pstd) atTop (𝓝 0)) ∧
      (∀ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) →
        Tendsto (fun n => ∫ ω, ((∫ x, f x * sampleDensity a (u n) (x,ω) ∂segment R)
          - L ω)^2 ∂Pstd) atTop (𝓝 0)) := by
  obtain ⟨L,he,hv,hu⟩ := common_limit hf hR ha
  refine ⟨L,he,fun v ht => ?_,fun u ht => ?_⟩
  · have hd := (tendsto_iff_dist_tendsto_zero.mp (hv v ht)).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at hd
    apply hd.congr'
    filter_upwards [near ht,(tendsto_nhdsWithin_iff.mp ht).1.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))]
      with n hn hp
    exact (mse_eq _ L (tested_radial a R hf hp hn.2)).symm
  · let w := fun n => if 0 < u n then u n else 1
    have hw : w =ᶠ[atTop] u := by
      filter_upwards [small ht] with n hn
      exact if_pos hn.1
    have hp (n : ℕ) : 0 < w n := by unfold w; split <;> positivity
    have hd := (tendsto_iff_dist_tendsto_zero.mp (hu w hp (ht.congr' hw.symm))).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at hd
    apply hd.congr'
    filter_upwards [hw] with n hn
    rw [← hn]
    exact (mse_eq _ L (tested_semi a R hf (hp n))).symm

end DiskDet.Semicircle
end
