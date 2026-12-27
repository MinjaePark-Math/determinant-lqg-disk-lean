import DiskDet.SemicircleRegularity

/-! # Testing Wick exponentials in probability L²

The Gaussian variables used below belong to the closed span of the
harmonic point evaluations. Each tested mass is a Bochner integral in
the same Hilbert space, so its norm is a true probabilistic second moment. -/

open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace
noncomputable section
namespace DiskDet.Semicircle
open HarmonicMass
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw;infer_instance

theorem wick_mem {X : H} (hx : X ∈ gaussianSpace) (a : ℝ) : MemLp (wickValue a X) 2 Pstd := by
  have hm : AEMeasurable (wickValue a X) Pstd :=
    ((aemeasurable_const.mul (Lp.memLp X).aemeasurable).sub aemeasurable_const).exp
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simp only [sq]
  exact ((wick_integrable (gaussianSpace.add_mem hx hx) a).mul_const _).congr
    (wick_product a X X).symm

open Classical in
def wickL2 (a : ℝ) (X : H) : H :=
  if h : X ∈ gaussianSpace then (wick_mem h a).toLp _ else 0

theorem wickL2_ae {X : H} (hx : X ∈ gaussianSpace) (a : ℝ) :
    ⇑(wickL2 a X) =ᵐ[Pstd] wickValue a X := by
  rw [wickL2,dif_pos hx]
  exact (wick_mem hx a).coeFn_toLp

theorem wick_inner {X Y : H} (hx : X ∈ gaussianSpace) (hy : Y ∈ gaussianSpace) (a : ℝ) :
    ⟪wickL2 a X,wickL2 a Y⟫_ℝ = exp (a^2/4 * ⟪X,Y⟫_ℝ) := by
  rw [L2.inner_def,← wick_pair hx hy a]
  apply integral_congr_ae
  filter_upwards [wickL2_ae hx a, wickL2_ae hy a] with ω h1 h2
  simp [h1,h2,RCLike.inner_apply,mul_comm]

variable {V W : ℝ → H} {f : ℝ → ℝ} {R a : ℝ}

theorem wick_cont (hc : Continuous V) (hv : ∀ x, V x ∈ gaussianSpace) (a : ℝ) :
    Continuous (fun x => wickL2 a (V x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Continuous (fun y => ‖wickL2 a (V y) - wickL2 a (V x)‖^2) := by
    simp_rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,
      wick_inner (hv _) (hv _) a]
    have hi : Continuous (fun y => ⟪V y,V x⟫_ℝ) := hc.inner continuous_const
    have hj : Continuous (fun y => ⟪V y,V y⟫_ℝ) := hc.inner hc
    fun_prop
  have hs := (Real.continuous_sqrt.comp h).continuousAt (x := x)
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _),ContinuousAt] using hs

def observable (a : ℝ) (f : ℝ → ℝ) (V : ℝ → H) (x : ℝ) := f x • wickL2 a (V x)
def mass (a R : ℝ) (f : ℝ → ℝ) (V : ℝ → H) : H := ∫ x, observable a f V x ∂segment R

theorem obs_cont (hf : Continuous f) (hc : Continuous V) (hv : ∀ x, V x ∈ gaussianSpace)
    (a : ℝ) : Continuous (observable a f V) :=
  hf.smul (wick_cont hc hv a)

theorem obs_int (hf : Continuous f) (hc : Continuous V) (hv : ∀ x, V x ∈ gaussianSpace)
    (a R : ℝ) : Integrable (observable a f V) (segment R) :=
  ((obs_cont hf hc hv a).intervalIntegrable (-R) R).1

def pairing (V W : ℝ → H) (z : ℝ × ℝ) := ⟪V z.1,W z.2⟫_ℝ
def weight (f : ℝ → ℝ) (z : ℝ × ℝ) := f z.1 * f z.2

theorem mass_inner (hf : Continuous f)
    (hc : Continuous V) (hv : ∀ x, V x ∈ gaussianSpace)
    (hd : Continuous W) (hw : ∀ x, W x ∈ gaussianSpace) (a R : ℝ) :
    ⟪mass a R f V, mass a R f W⟫_ℝ =
      ∫ z, weight f z * exponential a (pairing V W) z ∂area R := by
  have h1 := obs_int hf hc hv a R
  have h2 := obs_int hf hd hw a R
  have he (z : ℝ × ℝ) :
      weight f z * exponential a (pairing V W) z =
        ⟪observable a f V z.1,observable a f W z.2⟫_ℝ := by
    rw [observable,observable,real_inner_smul_left,real_inner_smul_right,wick_inner (hv _) (hw _),
      weight,exponential,pairing,mul_assoc]
  have hi : Integrable (fun z : ℝ × ℝ => ⟪observable a f V z.1,observable a f W z.2⟫_ℝ)
      ((segment R).prod (segment R)) := by
    refine (h1.norm.mul_prod h2.norm).mono'
      ((((obs_cont hf hc hv a).comp continuous_fst).inner
        ((obs_cont hf hd hw a).comp continuous_snd)).aestronglyMeasurable) ?_
    exact ae_of_all _ fun z => norm_inner_le_norm _ _
  simp_rw [he]
  rw [area,integral_prod _ hi,mass,mass,real_inner_comm,← integral_inner h1]
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_comm]
  exact ((innerSL ℝ (observable a f V x)).integral_comp_comm h2).symm


def testEnergy (a R : ℝ) (f : ℝ → ℝ) :=
  ∫ z, weight f z * exponential a boundaryK z ∂area R

theorem weighted_limit (hf : Continuous f) {k : ℕ → ℝ × ℝ → ℝ}
    (hk : ConvergesL1 a R k) :
    Tendsto (fun n => ∫ z, weight f z * exponential a (k n) z ∂area R)
      atTop (𝓝 (testEnergy a R f)) := by
  have hw : Continuous (weight f) := (hf.comp continuous_fst).mul (hf.comp continuous_snd)
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn hw.continuousOn
  have hb : ∀ᵐ z ∂area R, ‖weight f z‖ ≤ C := by
    filter_upwards [good_pair R] with z hz
    exact hC z ⟨abs_le.mp hz.1,abs_le.mp hz.2.1⟩
  have hi {g : ℝ × ℝ → ℝ} (hg : Integrable g (area R)) :
      Integrable (fun z => weight f z * g z) (area R) := by
    apply (hg.norm.const_mul C).mono' (hw.aestronglyMeasurable.mul hg.1)
    filter_upwards [hb] with z hz
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  have ht := hk.2.2.const_mul C
  rw [mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ ht
  filter_upwards [hk.2.1] with n hn
  rw [testEnergy,← integral_sub (hi hn) (hi hk.1),← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae ((hi hn).sub (hi hk.1)).norm
    ((hn.sub hk.1).norm.const_mul C)
  filter_upwards [hb] with z hz
  simp only [Pi.sub_apply,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

def radialVector (r x : ℝ) := pointL2 (r*chart x)

theorem radial_space (x : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    radialVector r x ∈ gaussianSpace := point_space (by rwa [radial_norm x hr])

theorem radial_cont {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) : Continuous (radialVector r) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc : ContinuousAt (fun y : ℝ => chart y) x :=
    (chart_cont (z := x) (by simp)).comp (f := Complex.ofReal) Complex.continuous_ofReal.continuousAt
  have hx : ‖(r:ℂ)*chart x‖ < 1 := by rwa [radial_norm x hr]
  exact (point_cont hx).comp (f := fun y : ℝ => (r:ℂ)*chart y) (continuousAt_const.mul hc)

def semiMass (a R : ℝ) (f : ℝ → ℝ) (s : ℝ) := mass a R f (fun x => meanVector x s)
def radialMass (a R : ℝ) (f : ℝ → ℝ) (t : ℝ) := mass a R f (radialVector t)

variable {u v : ℕ → ℝ}

theorem semi_inner_limit (hf : Continuous f) (hR : 0 ≤ R) (ha : a^2 < 2)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[>] 0))
    (hu' : ∀ n, 0 < u n) (hv' : ∀ n, 0 < v n) :
    Tendsto (fun n => ⟪semiMass a R f (u n), semiMass a R f (v n)⟫_ℝ)
      atTop (𝓝 (testEnergy a R f)) := by
  apply (weighted_limit hf (harmonic_L1 hR ha hu hv hu' hv')).congr'
  filter_upwards with n
  exact (mass_inner hf (mean_cont (hu' n)) (fun x => mean_mem x (hu' n))
    (mean_cont (hv' n)) (fun x => mean_mem x (hv' n)) a R).symm

theorem mixed_inner_limit (hf : Continuous f) (hR : 0 ≤ R) (ha : a^2 < 2)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[<] 1)) :
    Tendsto (fun n => ⟪semiMass a R f (u n), radialMass a R f (v n)⟫_ℝ)
      atTop (𝓝 (testEnergy a R f)) := by
  apply (weighted_limit hf (oneSemi_L1 hR ha hu hv)).congr'
  filter_upwards [small hu,near hv] with n hn hn'
  rw [semiMass,radialMass,mass_inner hf (mean_cont hn.1) (fun x => mean_mem x hn.1)
    (radial_cont hn'.1 hn'.2) (fun x => radial_space x hn'.1 hn'.2)]
  have he : pairing (fun x => meanVector x (u n)) (radialVector (v n)) = oneSemi (u n) (v n) :=
    funext fun z => meanVector_pair z.1 z.2 hn.1 hn'.1 hn'.2
  rw [he]

theorem radial_inner_limit (hf : Continuous f) (hR : 0 ≤ R) (ha : a^2 < 2)
    (hu : Tendsto u atTop (𝓝[<] 1)) (hv : Tendsto v atTop (𝓝[<] 1)) :
    Tendsto (fun n => ⟪radialMass a R f (u n), radialMass a R f (v n)⟫_ℝ)
      atTop (𝓝 (testEnergy a R f)) := by
  apply (weighted_limit hf (bothRadial_L1 hR ha hu hv)).congr'
  filter_upwards [near hu,near hv] with n hn hn'
  rw [radialMass,radialMass,mass_inner hf (radial_cont hn.1 hn.2)
    (fun x => radial_space x hn.1 hn.2) (radial_cont hn'.1 hn'.2)
    (fun x => radial_space x hn'.1 hn'.2)]
  have he : pairing (radialVector (u n)) (radialVector (v n)) = bothRadial (u n) (v n) := by
    funext z
    exact pointL2_inner (by rw [radial_norm _ hn.1]; exact hn.2) (by rw [radial_norm _ hn'.1];exact hn'.2)
  rw [he]



theorem distance_limit {X Y : ℕ → H} {c : ℝ}
    (hx : Tendsto (fun n => ⟪X n,X n⟫_ℝ) atTop (𝓝 c))
    (hy : Tendsto (fun n => ⟪Y n,Y n⟫_ℝ) atTop (𝓝 c))
    (hxy : Tendsto (fun n => ⟪X n,Y n⟫_ℝ) atTop (𝓝 c)) :
    Tendsto (fun n => dist (X n) (Y n)) atTop (𝓝 0) := by
  have ht := (hx.sub (hxy.const_mul 2)).add hy
  rw [show c-2*c+c=0 by ring] at ht
  have he : Tendsto (fun n => ‖X n - Y n‖^2) atTop (𝓝 0) := by
    simp only [norm_sub_sq_real,real_inner_self_eq_norm_sq] at ht ⊢
    exact ht
  simpa only [dist_eq_norm,sqrt_sq (norm_nonneg _),sqrt_zero] using he.sqrt

/-- The two harmonic approximations have vanishing mean-square distance. -/
theorem semi_radial_distance (hf : Continuous f) (hR : 0 ≤ R) (ha : a^2 < 2)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[<] 1))
    (hu' : ∀ n, 0 < u n) :
    Tendsto (fun n => dist (semiMass a R f (u n)) (radialMass a R f (v n))) atTop (𝓝 0) :=
  distance_limit (semi_inner_limit hf hR ha hu hu hu' hu')
    (radial_inner_limit hf hR ha hv hv) (mixed_inner_limit hf hR ha hu hv)

theorem radial_cauchy (hf : Continuous f) (hR : 0 ≤ R) (ha : a^2 < 2)
    (hv : Tendsto v atTop (𝓝[<] 1)) :
    CauchySeq (fun n => radialMass a R f (v n)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  by_contra! h
  choose m hm k hk he using h
  have hm' := hv.comp (tendsto_atTop_mono hm tendsto_id)
  have hk' := hv.comp (tendsto_atTop_mono hk tendsto_id)
  have hl := distance_limit (radial_inner_limit hf hR ha hm' hm')
    (radial_inner_limit hf hR ha hk' hk') (radial_inner_limit hf hR ha hm' hk')
  obtain ⟨i,hi⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  exact (not_lt.mpr (he i)) hi

theorem transfer_limit {X Y : ℕ → H} {L : H}
    (hd : Tendsto (fun n => dist (X n) (Y n)) atTop (𝓝 0)) (hy : Tendsto Y atTop (𝓝 L)) :
    Tendsto X atTop (𝓝 L) := by
  rw [tendsto_iff_dist_tendsto_zero] at hy ⊢
  have h := hd.add hy
  rw [add_zero] at h
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle (X n) (Y n) L) h

/-- A single probability L² random variable for every continuous test.
The radial and harmonic semicircle sequences may be chosen independently. -/
theorem common_limit (hf : Continuous f) (hR : 0 ≤ R) (ha : a^2 < 2) :
    ∃ L : H, ‖L‖^2 = testEnergy a R f ∧
      (∀ v : ℕ → ℝ, Tendsto v atTop (𝓝[<] 1) →
        Tendsto (fun n => radialMass a R f (v n)) atTop (𝓝 L)) ∧
      (∀ u : ℕ → ℝ, (∀ n, 0 < u n) → Tendsto u atTop (𝓝[>] 0) →
        Tendsto (fun n => semiMass a R f (u n)) atTop (𝓝 L)) := by
  obtain ⟨v,hv⟩ := exists_seq_tendsto (𝓝[<] (1:ℝ))
  obtain ⟨L,hl⟩ := cauchySeq_tendsto_of_complete (radial_cauchy hf hR ha hv)
  have hsq := tendsto_nhds_unique (hl.inner (𝕜 := ℝ) hl) (radial_inner_limit hf hR ha hv hv)
  rw [real_inner_self_eq_norm_sq] at hsq
  refine ⟨L,hsq,fun w hw => ?_,fun u hu' hu => ?_⟩
  · exact transfer_limit (distance_limit (radial_inner_limit hf hR ha hw hw)
      (radial_inner_limit hf hR ha hv hv) (radial_inner_limit hf hR ha hw hv)) hl
  · exact transfer_limit (semi_radial_distance hf hR ha hu hv hu') hl

end DiskDet.Semicircle
end
