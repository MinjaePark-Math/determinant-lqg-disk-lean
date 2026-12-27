import DiskDet.SemicircleMajorant

/-! # Second moments of the retained masses on compact intervals -/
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

local instance (C : ℝ) : IsFiniteMeasure (area C) := by unfold area; infer_instance

variable {f : ℝ → ℝ≥0∞}

def retainedTest (B : SmoothBasis) (a b C r : ℝ) (l : ℕ) (f : ℝ → ℝ≥0∞) (ω : Ω) :=
  ∫⁻ x, retained B a b r l (x,ω) * f x ∂segment C

theorem retainedTest_meas (hr : 0 < r) (a b C : ℝ) (l : ℕ) (hf : Measurable f) :
    Measurable (retainedTest B a b C r l f) :=
  ((retained_meas B hr a b l).mul (hf.comp measurable_fst)).lintegral_prod_left'

theorem retainedKernel_meas (hr : 0 < r) (hs : 0 < s) (a b : ℝ) (l : ℕ) :
    Measurable (retainedKernel B a b r s l) := by
  have hm : Measurable (fun p : Pairs × Ω =>
      retained B a b r l (p.1.1,p.2) * retained B a b s l (p.1.2,p.2)) :=
    ((retained_meas B hr a b l).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((retained_meas B hs a b l).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact hm.lintegral_prod_right'

theorem weighted_product {E : Type*} [MeasurableSpace E] (μ : Measure E) [SFinite μ]
    (ν : Measure ℝ) [SFinite ν] (X Y : ℝ × E → ℝ≥0∞) (hX : Measurable X)
    (hY : Measurable Y) (hf : Measurable f) (hf' : ∀ x, f x ≤ 1) :
    (∫⁻ ω, (∫⁻ x, X (x,ω) * f x ∂ν) * (∫⁻ y, Y (y,ω) * f y ∂ν) ∂μ) =
      ∫⁻ p, (∫⁻ ω, X (p.1,ω) * Y (p.2,ω) ∂μ) * (f p.1 * f p.2) ∂ν.prod ν := by
  let U := fun (ω : E) (x : ℝ) => X (x,ω) * f x
  let V := fun (ω : E) (x : ℝ) => Y (x,ω) * f x
  have hu : Measurable (Function.uncurry U) :=
    (hX.comp measurable_swap).mul (hf.comp measurable_snd)
  have hv : Measurable (Function.uncurry V) :=
    (hY.comp measurable_swap).mul (hf.comp measurable_snd)
  have hu' (ω : E) : Measurable (U ω) := hu.comp (measurable_const.prodMk measurable_id)
  have hv' (ω : E) : Measurable (V ω) := hv.comp (measurable_const.prodMk measurable_id)
  let T := fun (ω : E) (p : Pairs) => U ω p.1 * V ω p.2
  have hT : Measurable (Function.uncurry T) :=
    (hu.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hv.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have he (ω) : (∫⁻ x, X (x,ω) * f x ∂ν) * (∫⁻ y, Y (y,ω) * f y ∂ν) =
      ∫⁻ p, T ω p ∂ν.prod ν :=
    (lintegral_prod_mul (hu' ω).aemeasurable (hv' ω).aemeasurable).symm
  simp_rw [he]
  rw [lintegral_lintegral_swap hT.aemeasurable]
  apply lintegral_congr_ae
  apply ae_of_all
  intro p
  have hc : f p.1 * f p.2 ≠ ⊤ :=
    ne_of_lt ((mul_le_one' (hf' _) (hf' _)).trans_lt ENNReal.one_lt_top)
  dsimp only
  rw [← lintegral_mul_const' _ _ hc]
  apply lintegral_congr_ae
  exact ae_of_all _ fun ω => mul_mul_mul_comm (X (p.1,ω)) (f p.1) (Y (p.2,ω)) (f p.2)

theorem retained_product (hr : 0 < r) (hs : 0 < s) (a b C : ℝ) (l : ℕ)
    (hf : Measurable f) (hf' : ∀ x, f x ≤ 1) :
    (∫⁻ ω, retainedTest B a b C r l f ω * retainedTest B a b C s l f ω ∂freeSource) =
      ∫⁻ p, retainedKernel B a b r s l p * (f p.1 * f p.2) ∂area C := by
  exact weighted_product freeSource (segment C) _ _ (retained_meas B hr a b l)
    (retained_meas B hs a b l) hf hf'

def retainedBudget (a b C : ℝ) (l : ℕ) :=
  ∫⁻ p, ENNReal.ofReal (retainedMajor a b C l p) ∂area C

theorem retainedBudget_lt (hC : 0 ≤ C) (hab : rate a b < 1) (l : ℕ) :
    retainedBudget a b C l < ⊤ := by
  have hp (p : Pairs) : 0 ≤ retainedMajor a b C l p := by
    unfold retainedMajor
    exact add_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _))
  rw [retainedBudget,← ofReal_integral_eq_lintegral_ofReal
    (retainedMajor_integrable hC hab l) (ae_of_all _ hp)]
  exact ENNReal.ofReal_lt_top

theorem retained_product_bound (ha : 0 < a) (hb : a < b) (hr : 0 < r) (hs : 0 < s)
    (hrl : r ≤ delta l) (hsl : s ≤ delta l) (C : ℝ)
    (hf : Measurable f) (hf' : ∀ x, f x ≤ 1) :
    (∫⁻ ω, retainedTest B a b C r l f ω * retainedTest B a b C s l f ω ∂freeSource) ≤
      retainedBudget a b C l := by
  rw [retained_product B hr hs a b C l hf hf']
  apply lintegral_mono_ae
  filter_upwards [retained_bound B ha hb hr hs hrl hsl C] with p hp
  exact (mul_le_of_le_one_right' (mul_le_one' (hf' _) (hf' _))).trans hp

/-- For each subcritical parameter there is a single barrier slope which
works for all compact intervals, cutoff indices, and bounded unit tests. -/
theorem retained_second_moment (ha : 0 < a) (ha' : a < 2) :
    ∃ b : ℝ, a < b ∧ rate a b < 1 ∧ ∀ C : ℝ, 0 ≤ C → ∀ l : ℕ,
      ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ r : ℝ, 0 < r → r ≤ delta l →
        ∀ f : ℝ → ℝ≥0∞, Measurable f → (∀ x, f x ≤ 1) →
          (∫⁻ ω, (retainedTest B a b C r l f ω)^2 ∂freeSource) ≤ D := by
  obtain ⟨b,hb,hab⟩ := choose_barrier ha ha'
  refine ⟨b,hb,hab,fun C hC l => ⟨_,retainedBudget_lt hC hab l,?_⟩⟩
  intro r hr hrl f hf hf'
  simp only [pow_two]
  exact retained_product_bound B ha hb hr hr hrl hrl C hf hf'

end DiskDet.Semicircle
end
