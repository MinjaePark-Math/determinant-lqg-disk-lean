import DiskDet.SemicircleSamples
import DiskDet.CircleBase

/-! # The change from real coordinates to normalized arclength

The reference measure used by the Fourier construction is Haar probability.
Compute its integrals by averaging rotations and changing variables, using
the same Cayley chart as the semicircle kernels. -/
open MeasureTheory Real Filter Topology Set
noncomputable section
namespace DiskDet.Semicircle
open Sobolev.Chart UniformEmbedding
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000

def turn (t : ℝ) : Boundary := ⟨-((Circle.exp t : Circle) : ℂ),by simp⟩

theorem turn_cont : Continuous turn :=
  Continuous.subtype_mk ((continuous_subtype_val.comp Circle.exp.continuous).neg) _

theorem turn_periodic : Function.Periodic turn (2*π) := by
  intro t
  apply Subtype.ext
  simp only [turn,Circle.exp_add,Circle.coe_mul,Circle.coe_exp,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I,mul_one]

theorem turn_rotation (t : ℝ) (z : Boundary) :
    CircleSupport.rotate (turn t) z = turn (t+z.val.arg) := by
  have hz := Complex.norm_mul_exp_arg_mul_I z.val
  rw [z.property,Complex.ofReal_one,one_mul] at hz
  apply Subtype.ext
  change (turn t).val * z.val = _
  simp only [turn,Circle.exp_add,Circle.coe_mul,Circle.coe_exp,hz,neg_mul]

variable {g : Boundary → ℝ}

theorem shifted_integral (g : Boundary → ℝ) (z : Boundary) :
    (∫ t in -π..π, g (CircleSupport.rotate (turn t) z)) = ∫ t in -π..π, g (turn t) := by
  have hp : Function.Periodic (fun t => g (turn t)) (2*π) := fun t => congrArg g (turn_periodic t)
  simp_rw [turn_rotation]
  rw [intervalIntegral.integral_comp_add_right (fun t => g (turn t))]
  have h := hp.intervalIntegral_add_eq (-π+z.val.arg) (-π)
  rwa [show -π+z.val.arg+2*π=π+z.val.arg by ring,show -π+2*π=π by ring] at h

theorem rotation_integral (hg : Continuous g) (t : ℝ) :
    (∫ z, g (CircleSupport.rotate (turn t) z) ∂arcLaw) = ∫ z, g z ∂arcLaw := by
  have h := arc_rotation (turn t)
  rw [← integral_map h.measurable.aemeasurable hg.aestronglyMeasurable,h.map_eq]

theorem angle_integral (hg : Continuous g) :
    (∫ t in -π..π, g (turn t)) = (2*π) * ∫ z, g z ∂arcLaw := by
  let F := fun t z => g (CircleSupport.rotate (turn t) z)
  have hc : Continuous (Function.uncurry F) := by
    have h : Continuous (fun p : ℝ × Boundary => CircleSupport.rotate (turn p.1) p.2) := by
      apply continuous_induced_rng.mpr
      exact (continuous_subtype_val.comp (turn_cont.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)
    exact hg.comp h
  have hi : Integrable (Function.uncurry F) ((segment π).prod arcLaw) := by
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := -π) (b := π) |>.prod
      (isCompact_univ (X := Boundary))).exists_bound_of_continuousOn hc.continuousOn
    apply (integrable_const C).mono' hc.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (seg_bound π)] with p hp
    exact hC p ⟨abs_le.mp hp,mem_univ _⟩
  have h := integral_integral_swap (f := F) hi
  have hle : -π ≤ π := by linarith [pi_pos]
  have he (z : Boundary) : (∫ t, F t z ∂segment π) = ∫ t in -π..π, g (turn t) := by
    rw [segment,← intervalIntegral.integral_of_le hle]
    exact shifted_integral g z
  have hf (t : ℝ) : (∫ z, F t z ∂arcLaw) = ∫ z, g z ∂arcLaw := rotation_integral hg t
  simp_rw [he,hf] at h
  rw [segment,← intervalIntegral.integral_of_le hle,intervalIntegral.integral_const,
    smul_eq_mul,show π - -π = 2 * π by ring, integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at h
  exact h.symm

def angle (x : ℝ) := 2 * arctan x

theorem turn_angle (x : ℝ) : turn (angle x) = edge x := by
  apply Subtype.ext
  have hd : (x:ℂ)+Complex.I ≠ 0 := den (by simp)
  have hx : 0 < 1+x^2 := by positivity
  have hs : ((↑(√(1+x^2)) : ℂ))^2 = 1 + (x:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt hx.le
  change -Complex.exp (↑(2 * arctan x) * Complex.I) = ((x:ℂ)-Complex.I)/(x+Complex.I)
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,mul_assoc,two_mul,Complex.exp_add,← sq,
    Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos,cos_arctan,sin_arctan,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_div]
  rw [eq_div_iff hd,div_mul_eq_mul_div,← add_div,div_pow,hs]
  have hn : 1+(x:ℂ)^2 ≠ 0 := by exact_mod_cast hx.ne'
  field_simp
  linear_combination -(2*(x:ℂ) + (x:ℂ)^3+(x:ℂ)^2*Complex.I) * Complex.I_sq

/-- Support in the part of the boundary parametrized by [-R,R]. -/
def LocalTest (g : Boundary → ℝ) (R : ℝ) : Prop :=
  ∀ t : ℝ, angle R ≤ |t| → |t| ≤ π → g (turn t) = 0

variable {R : ℝ}

theorem cut_angle (hg : Continuous g) (hs : LocalTest g R) :
    (∫ t in angle (-R)..angle R, g (turn t)) = ∫ t in -π..π, g (turn t) := by
  have hc := hg.comp turn_cont
  have ha : angle (-R) = -angle R := by simp [angle,arctan_neg]
  have hb : angle R ≤ π := by unfold angle; linarith [arctan_lt_pi_div_two R]
  have h₁ : (∫ t in -π..angle (-R), g (turn t)) = 0 := by
    rw [ha,← intervalIntegral.integral_zero (μ := volume) (a := -π) (b := -angle R)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (neg_le_neg hb)]
    intro t ht
    exact hs t (by linarith [ht.2,neg_le_abs t]) (abs_le.mpr ⟨ht.1,by
        unfold angle at ht; linarith [ht.2,neg_pi_div_two_lt_arctan R]⟩)
  have h₂ : (∫ t in angle R..π, g (turn t)) = 0 := by
    rw [← intervalIntegral.integral_zero (μ := volume) (a := angle R) (b := π)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hb]
    intro t ht
    exact hs t (ht.1.trans (le_abs_self _)) (abs_le.mpr ⟨by
      unfold angle at ht; linarith [ht.1,neg_pi_div_two_lt_arctan R],ht.2⟩)
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-π) (angle (-R))) (hc.intervalIntegrable (μ := volume) (angle (-R)) (angle R))
  have k := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-π) (angle R)) (hc.intervalIntegrable (μ := volume) (angle R) π)
  simp only [Function.comp_def,h₁,h₂,zero_add,add_zero] at h k
  exact h.trans k

def pullTest (g : Boundary → ℝ) (x : ℝ) := g (edge x) / (π * (1+x^2))

theorem pullTest_cont (hg : Continuous g) : Continuous (pullTest g) :=
  (hg.comp edge_cont).div (by fun_prop) (fun x => by positivity)

theorem arc_integral (hg : Continuous g) (hR : 0 ≤ R) (hs : LocalTest g R) :
    (∫ x, pullTest g x ∂segment R) = ∫ z, g z ∂arcLaw := by
  have he := intervalIntegral.integral_comp_mul_deriv (a := -R) (b := R)
    (f := angle) (f' := fun x => 2 * (1/(1+x^2)))
    (fun x _ => (Real.hasDerivAt_arctan x).const_mul 2)
    (show Continuous (fun x : ℝ => 2 * (1/(1+x^2))) by fun_prop (disch := intro x; positivity)).continuousOn (hg.comp turn_cont)
  simp only [Function.comp_def,turn_angle] at he
  rw [cut_angle hg hs,angle_integral hg,intervalIntegral.integral_of_le (by linarith : -R ≤ R)] at he
  apply mul_left_cancel₀ (by positivity : (2:ℝ)*π ≠ 0)
  rw [← he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold pullTest
  field_simp

theorem radial_test (hg : Continuous g) (hR : 0 ≤ R) (hs : LocalTest g R)
    (a : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) (ω : ℕ → ℝ) :
    (∫ x, pullTest g x * density a r ω (edge x) ∂segment R) =
      ∫ z, g z ∂(radialMeasure arcLaw a hr hr' ω : Measure Boundary) := by
  have hd := continuous_density a hr hr' ω
  have hm := hd.measurable.ennreal_ofReal
  change _ = ∫ z, g z ∂arcLaw.withDensity (fun z => ENNReal.ofReal (density a r ω z))
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hpos (z : Boundary) : 0 ≤ density a r ω z := (Real.exp_pos _).le
  simp only [ENNReal.toReal_ofReal (hpos _),smul_eq_mul]
  have hs' : LocalTest (fun z => density a r ω z * g z) R := by
    intro t hl hu
    simp only [hs t hl hu,mul_zero]
  rw [← arc_integral (hd.mul hg) hR hs']
  apply integral_congr_ae
  filter_upwards with x
  unfold pullTest
  ring

end DiskDet.Semicircle
end
