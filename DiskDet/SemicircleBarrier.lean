import DiskDet.SemicircleGlobal

/-! # A uniform radial barrier estimate for the full semicircle field

This step is independent of the second-moment restriction. The barrier
uses the same harmonic coordinates as the radial construction. -/
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => FreeSample
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

open HarmonicMass HarmonicKernel Barrier
open scoped ComplexConjugate InnerProductSpace
local notation "H" => Lp ℝ 2 Pstd
variable (B : SmoothBasis) (x y : ℝ) {r a b : ℝ}

theorem cross_scale {z : ℂ} (hz : 0 ≤ z.im) (k : ℕ) :
    cross z y (R k) ≤ 2 * scale k + 2 * log 2 := by
  let u := chart z * conj ((R k : ℂ) * chart y)
  have hu : ‖u‖ ≤ R k := by
    rw [show ‖u‖ = ‖chart z‖ * R k by
      unfold u
      rw [norm_mul,Complex.norm_conj,radial_norm y (Rpos k).le]]
    exact mul_le_of_le_one_left (Rpos k).le (chart_le hz)
  have hn : 1 - R k ≤ ‖1 - u‖ := by
    have h := (le_abs_self _).trans (abs_norm_sub_norm_le (1:ℂ) u)
    rw [norm_one] at h
    linarith
  have he : exp (-scale k) ≤ 2 * ‖1-u‖ := by
    change delta k ≤ _
    nlinarith [Rspec k,sq_nonneg (1 - R k)]
  have hh := log_le_log (exp_pos _) he
  rw [log_exp,log_mul (by norm_num) (by linarith [Rlt k] : ‖1-u‖ ≠ 0)] at hh
  change -2 * log ‖1-u‖ ≤ _
  linarith

theorem mixed_scale (hr : 0 < r) (k : ℕ) :
    mixed x r y (R k) ≤ 2 * scale k + 2 * log 2 := by
  unfold mixed
  rw [← avg_const x r (2 * scale k + 2 * log 2)]
  exact avg_compare (good_cross x y hr (Rpos k).le (Rlt k)) (good_const _ _ _)
    fun θ ht => cross_scale y (arch_pos x hr ht).le k

theorem wick_smul_ae (X : H) (a : ℝ) :
    wickValue 1 (a • X) =ᵐ[Pstd] wickValue a X := by
  filter_upwards [Lp.coeFn_smul a X] with ω h
  rw [wickValue,wickValue,h,Pi.smul_apply,smul_eq_mul,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs]
  congr 1
  ring

theorem wick_two_weights {X Y : H} (hx : X ∈ gaussianSpace) (hy : Y ∈ gaussianSpace)
    (a b : ℝ) :
    (∫ ω, wickValue a X ω * wickValue b Y ω ∂Pstd) = exp (a*b/4 * ⟪X,Y⟫_ℝ) := by
  have he := wick_pair (gaussianSpace.smul_mem a hx) (gaussianSpace.smul_mem b hy) 1
  have h := integral_congr_ae ((wick_smul_ae X a).mul (wick_smul_ae Y b))
  simp only [Pi.mul_apply] at h
  rw [h,real_inner_smul_left,real_inner_smul_right] at he
  rw [he]
  congr 1
  ring

theorem full_radial_weights (hr : 0 < r) (a b : ℝ) (k : ℕ) :
    (∫ ω, fullDensity B a r (x,ω) * W b k ω.2 (edge y) ∂freeSource) =
      exp (a*b/4 * mixed x r y (R k)) := by
  unfold fullDensity freeSource
  simp only [mul_assoc]
  rw [integral_prod_mul (fun ω => bulkDensity B a r (x,ω))
      (fun ω => sampleDensity a r (x,ω) * W b k ω (edge y)),bulkDensity_mean B x hr,one_mul]
  have hy := radial_space y (Rpos k).le (Rlt k)
  have hw : (fun ω => W b k ω (edge y)) =ᵐ[Pstd] wickValue b (radialVector (R k) y) :=
    (radial_density_ae b y (Rpos k) (Rlt k)).symm.trans (wickL2_ae hy b)
  have h := integral_congr_ae ((sampleDensity_ae x hr a).mul hw)
  simp only [Pi.mul_apply] at h
  rw [h,wick_two_weights (mean_mem x hr) hy,radialVector,meanVector_pair x y hr (Rpos k).le (Rlt k)]

def price (a b : ℝ) (k : ℕ) := exp (((b-a)^2/4 - (b-a)/2*b) * scale k)

def cost (B : SmoothBasis) (a b r x : ℝ) (k : ℕ) (ω : Ω) :=
  fullDensity B a r (x,ω) * W (b-a) k ω.2 (edge x) * price a b k

theorem cost_meas (hr : 0 < r) (a b : ℝ) (k : ℕ) :
    Measurable (cost B a b r x k) :=
  (((fullDensity_meas B hr a).comp (measurable_const.prodMk measurable_id)).mul
    ((slice (Wmeas (b-a) k) (edge x)).comp measurable_snd)).mul measurable_const

theorem cost_bound (hr : 0 < r) (ha : 0 < a) (hab : a < b) (k : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (cost B a b r x k ω) ∂freeSource) ≤ lossBound a b k := by
  have he : (∫ ω, cost B a b r x k ω ∂freeSource) =
      exp (a*(b-a)/4 * mixed x r x (R k)) * price a b k := by
    unfold cost
    rw [integral_mul_const,full_radial_weights B x x hr]
  have hi : Integrable (cost B a b r x k) freeSource :=
    Integrable.of_integral_ne_zero (he.trans_ne (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)))
  have hp (ω : Ω) : 0 ≤ cost B a b r x k ω :=
    (mul_pos (mul_pos (fullDensity_pos B _ _ _) (exp_pos _)) (exp_pos _)).le
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp),he,price,← exp_add,lossBound]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have hc := mul_le_mul_of_nonneg_left (mixed_scale x x hr k)
    (show 0 ≤ a*(b-a)/4 by have := sub_pos.mpr hab; positivity)
  linarith only [hc]

open scoped Classical in
def discarded (B : SmoothBasis) (a b r : ℝ) (l : ℕ) (p : ℝ × Ω) : ℝ≥0∞ :=
  if keep b l p.2.2 (edge p.1) then 0 else ENNReal.ofReal (fullDensity B a r p)

theorem discarded_meas (hr : 0 < r) (a b : ℝ) (l : ℕ) :
    Measurable (discarded B a b r l) := by
  have hs : MeasurableSet {p : (ℕ → ℝ) × Boundary | keep b l p.1 p.2} := by
    simp only [keep,setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (Xmeas k) measurable_const
  have hm : Measurable (fun p : ℝ × Ω => (p.2.2,edge p.1)) :=
    (measurable_snd.comp measurable_snd).prodMk (edge_cont.measurable.comp measurable_fst)
  have hk : MeasurableSet {p : ℝ × Ω | keep b l p.2.2 (edge p.1)} := hm hs
  exact Measurable.ite hk measurable_const (fullDensity_meas B hr a).ennreal_ofReal

theorem discarded_le (hab : a < b) (r : ℝ) (l : ℕ) (ω : Ω) :
    discarded B a b r l (x,ω) ≤ ∑' j, ENNReal.ofReal (cost B a b r x (j+l) ω) := by
  unfold discarded
  split
  · exact zero_le _
  next h =>
    change ¬ keep b l ω.2 (edge x) at h
    unfold keep at h
    push_neg at h
    obtain ⟨k,hk,hx⟩ := h
    apply le_trans _ (ENNReal.le_tsum (f := fun j => ENNReal.ofReal (cost B a b r x (j+l) ω)) (k-l))
    rw [Nat.sub_add_cancel hk,cost,Weq,price,mul_assoc,← exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply le_mul_of_one_le_right (fullDensity_pos B _ _ _).le
    apply one_le_exp_iff.mpr
    linarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hx)]

theorem discarded_mean (hr : 0 < r) (ha : 0 < a) (hab : a < b) (l : ℕ) :
    (∫⁻ ω, discarded B a b r l (x,ω) ∂freeSource) ≤ lossTail a b l := by
  apply le_trans (lintegral_mono (discarded_le B x hab r l))
  rw [lintegral_tsum (fun j => (cost_meas B x hr a b (j+l)).ennreal_ofReal.aemeasurable)]
  exact ENNReal.tsum_le_tsum (fun j => cost_bound B x hr ha hab (j+l))

/-- Expected discarded Wick mass on the whole circle, uniformly in radius. -/
theorem discarded_total (hr : 0 < r) (ha : 0 < a) (hab : a < b) (l : ℕ) :
    (∫⁻ ω, ∫⁻ x, discarded B a b r l (x,ω) ∂lineLaw ∂freeSource) ≤ lossTail a b l := by
  rw [← lintegral_lintegral_swap (f := fun x ω => discarded B a b r l (x,ω))
    (discarded_meas B hr a b l).aemeasurable]
  exact (lintegral_mono (fun x => discarded_mean B x hr ha hab l)).trans
    (by simp)

theorem discarded_uniform (ha : 0 < a) (hab : a < b) :
    Tendsto (fun l => ⨆ r : ℝ, ⨆ _ : 0 < r,
      ∫⁻ ω, ∫⁻ x, discarded B a b r l (x,ω) ∂lineLaw ∂freeSource) atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (loss_zero hab)
    (fun _ => zero_le _) (fun l => iSup_le fun _ => iSup_le fun hr => discarded_total B hr ha hab l)

end DiskDet.Semicircle
end
