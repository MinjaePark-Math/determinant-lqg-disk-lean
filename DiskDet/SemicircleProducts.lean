import DiskDet.SemicircleBulkWick

/-! # Second moments of the random test integrals

An exponential covariance identity at each pair of spatial points,
together with integrability of the deterministic kernel, suffices
to justify Fubini for the product and for signed continuous tests. -/
open MeasureTheory Real Filter Topology Set
noncomputable section
namespace DiskDet.Semicircle
open Sobolev
local notation "P" => ℝ × ℝ
local notation "Ω" => FreeSample
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 100000

local instance (R : ℝ) : IsFiniteMeasure (area R) := by unfold area; infer_instance

def tested (R : ℝ) (f : ℝ → ℝ) (X : ℝ × Ω → ℝ) (ω : Ω) :=
  ∫ x, f x * X (x,ω) ∂segment R

def expected (R a : ℝ) (f : ℝ → ℝ) (K : P → ℝ) :=
  ∫ z, weight f z * exponential a K z ∂area R

variable {X Y : ℝ × Ω → ℝ} {f : ℝ → ℝ} {K : P → ℝ} {R a : ℝ}

theorem product_integral (hx : Measurable X) (hy : Measurable Y)
    (hxp : ∀ z, 0 ≤ X z) (hyp : ∀ z, 0 ≤ Y z)
    (hp : ∀ x y, (∫ ω, X (x,ω) * Y (y,ω) ∂freeSource) = exponential a K (x,y))
    (hi : Integrable (exponential a K) (area R)) (hf : Continuous f) :
    Integrable (fun ω => tested R f X ω * tested R f Y ω) freeSource ∧
    (∫ ω, tested R f X ω * tested R f Y ω ∂freeSource) = expected R a f K := by
  let U : P × Ω → ℝ := fun p => X (p.1.1,p.2) * Y (p.1.2,p.2)
  have hm : Measurable U :=
    (hx.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hy.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have he (z : P) : (∫ ω, U (z,ω) ∂freeSource) = exponential a K z := hp z.1 z.2
  have hu : Integrable U ((area R).prod freeSource) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_,?_⟩
    · filter_upwards with z
      exact Integrable.of_integral_ne_zero (by rw [he];exact (exp_pos _).ne')
    · have hn (z : P) (ω : Ω) : ‖U (z,ω)‖ = U (z,ω) :=
        Real.norm_of_nonneg (mul_nonneg (hxp _) (hyp _))
      simp_rw [hn,he]
      exact hi
  have hc : Continuous (weight f) := (hf.comp continuous_fst).mul (hf.comp continuous_snd)
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn hc.continuousOn
  let V : P × Ω → ℝ := fun p => weight f p.1 * U p
  have hv : Integrable V ((area R).prod freeSource) := by
    refine (hu.norm.const_mul C).mono'
      (((hc.measurable.comp measurable_fst).mul hm).aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (good_pair R)] with p h
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _ ⟨abs_le.mp h.1,abs_le.mp h.2.1⟩) (norm_nonneg _)
  have hv' (ω : Ω) : (∫ z, V (z,ω) ∂area R) = tested R f X ω * tested R f Y ω := by
    unfold tested
    rw [← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards with z
    exact mul_mul_mul_comm _ _ _ _
  constructor
  · exact hv.integral_prod_right.congr (ae_of_all _ hv')
  · simp_rw [← hv']
    rw [← integral_integral_swap (f := fun z ω => V (z,ω)) hv]
    apply integral_congr_ae
    filter_upwards with z
    exact (integral_const_mul (weight f z) (fun ω => U (z,ω))).trans
      (congrArg (fun t => weight f z * t) (he z))

def pureDensity (a r : ℝ) (p : ℝ × Ω) := sampleDensity a r (p.1,p.2.2)

theorem pure_meas (a : ℝ) {r : ℝ} (hr : 0 < r) : Measurable (pureDensity a r) :=
  (measurable_sampleDensity a hr).comp
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

theorem pure_pair (a x y : ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∫ ω, pureDensity a r (x,ω) * pureDensity a s (y,ω) ∂freeSource) =
      exponential a (harmonicPair r s) (x,y) := by
  let Q := Loops.coordinateLaw 1
  letI : IsProbabilityMeasure Q := by unfold Q Loops.coordinateLaw;infer_instance
  have h := integral_prod_mul (μ := Q) (ν := Q) (fun _ => (1:ℝ))
    (fun ω => sampleDensity a r (x,ω) * sampleDensity a s (y,ω))
  simp only [one_mul,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,
    one_smul] at h
  exact h.trans (sampleDensity_pair x y hr hs a)

theorem error_integral (B : SmoothBasis) {r : ℝ} (hr : 0 < r) (hf : Continuous f)
    (h₁ : Integrable (exponential a (fullPair hr hr)) (area R))
    (h₂ : Integrable (exponential a (harmonicPair r r)) (area R)) :
    MemLp (tested R f (fullDensity B a r)) 2 freeSource ∧
    MemLp (tested R f (pureDensity a r)) 2 freeSource ∧
    (∫ ω, (tested R f (fullDensity B a r) ω - tested R f (pureDensity a r) ω)^2 ∂freeSource) =
      expected R a f (fullPair hr hr) - expected R a f (harmonicPair r r) := by
  have hx := fullDensity_meas B hr a
  have hy := pure_meas a hr
  have hp (p : ℝ × Ω) : 0 ≤ fullDensity B a r p :=
    mul_nonneg (exp_pos _).le (exp_pos _).le
  have hq (p : ℝ × Ω) : 0 ≤ pureDensity a r p := (exp_pos _).le
  obtain ⟨hi,he⟩ := product_integral hx hx hp hp (fun x y => fullDensity_pair B x y hr hr a) h₁ hf
  obtain ⟨hj,hg⟩ := product_integral hx hy hp hq (fun x y => mixedDensity_pair B x y hr hr a) h₂ hf
  obtain ⟨hk,hh⟩ := product_integral hy hy hq hq (fun x y => pure_pair a x y hr hr) h₂ hf
  let X := tested R f (fullDensity B a r)
  let Y := tested R f (pureDensity a r)
  have hsub : Integrable (fun ω => X ω * X ω - 2 * (X ω * Y ω)) freeSource :=
    hi.sub (hj.const_mul _)
  have hm {Z : ℝ × Ω → ℝ} (hz : Measurable Z)
      (h : Integrable (fun ω => tested R f Z ω * tested R f Z ω) freeSource) :
      MemLp (tested R f Z) 2 freeSource := by
    have he : Measurable (fun p : Ω × ℝ => f p.2 * Z (p.2,p.1)) :=
      (hf.measurable.comp measurable_snd).mul (hz.comp (measurable_snd.prodMk measurable_fst))
    rw [memLp_two_iff_integrable_sq (show AEStronglyMeasurable (tested R f Z) freeSource from
      (he.stronglyMeasurable.integral_prod_right' (ν := segment R)).aestronglyMeasurable)]
    simpa only [sq] using h
  refine ⟨hm hx hi,hm hy hk,?_⟩
  change (∫ ω, (X ω - Y ω)^2 ∂freeSource) = _
  simp_rw [show ∀ ω, (X ω - Y ω)^2 =
    X ω * X ω - 2 * (X ω * Y ω) + Y ω * Y ω from fun ω => by ring]
  rw [integral_add hsub hk,integral_sub hi (hj.const_mul 2),integral_const_mul,he,hg,hh]
  ring

end DiskDet.Semicircle
end
