import DiskDet.SemicircleMomentLimit

/-! # Mean-square Cauchy property of the retained approximations -/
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

variable {f : ℝ → ℝ≥0∞} {u v : ℕ → ℝ}

theorem retained_ae_finite (ha : 0 < a) (hab : a < b) (hb : rate a b < 1)
    (hC : 0 ≤ C) (hr : 0 < r) (hrl : r ≤ delta l) (hf : Measurable f) (hf' : ∀ x, f x ≤ 1) :
    ∀ᵐ ω ∂freeSource, retainedTest B a b C r l f ω ≠ ⊤ := by
  have he := (retained_product_bound B ha hab hr hr hrl hrl C hf hf').trans_lt
    (retainedBudget_lt hC hb l)
  have hm := retainedTest_meas B hr a b C l hf
  filter_upwards [ae_lt_top (hm.mul hm) he.ne] with ω hω
  intro h
  simp [h] at hω

def retainedMoment (B : SmoothBasis) (a b C r s : ℝ) (l : ℕ) (f : ℝ → ℝ≥0∞) :=
  ∫⁻ ω, retainedTest B a b C r l f ω * retainedTest B a b C s l f ω ∂freeSource

theorem retained_gap (ha : 0 < a) (hab : a < b) (hb : rate a b < 1)
    (hC : 0 ≤ C) (hr : 0 < r) (hrl : r ≤ delta l) (hs : 0 < s) (hsl : s ≤ delta l)
    (hf : Measurable f) (hf' : ∀ x, f x ≤ 1) :
    (∫⁻ ω, gapSq (retainedTest B a b C r l f ω) (retainedTest B a b C s l f ω) ∂freeSource) =
      (retainedMoment B a b C r r l f + retainedMoment B a b C s s l f) -
      (retainedMoment B a b C r s l f + retainedMoment B a b C r s l f) := by
  let U := retainedTest B a b C r l f
  let V := retainedTest B a b C s l f
  have he := ((retained_product_bound B ha hab hr hs hrl hsl C hf hf').trans_lt
    (retainedBudget_lt hC hb l)).ne
  have hm := retainedTest_meas B hr a b C l hf
  have hn := retainedTest_meas B hs a b C l hf
  have hi : (∫⁻ ω, gapSq (U ω) (V ω) + (U ω * V ω + U ω * V ω) ∂freeSource) =
      ∫⁻ ω, U ω * U ω + V ω * V ω ∂freeSource := by
    apply lintegral_congr_ae
    filter_upwards [retained_ae_finite B ha hab hb hC hr hrl hf hf',
      retained_ae_finite B ha hab hb hC hs hsl hf hf'] with ω h₁ h₂
    exact gap_decomp h₁ h₂
  unfold U V at hi
  rw [lintegral_add_right _ ((hm.mul hn).add (hm.mul hn)),
    lintegral_add_left (hm.mul hn),lintegral_add_left (hm.mul hm)] at hi
  unfold retainedMoment
  rw [← hi,ENNReal.add_sub_cancel_right (ENNReal.add_ne_top.mpr ⟨he,he⟩)]

theorem retained_mean_square (ha : 0 < a) (hab : a < b) (hb : rate a b < 1)
    (hC : 0 ≤ C) (l : ℕ) (hf : Measurable f) (hf' : ∀ x, f x ≤ 1)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[>] 0)) :
    Tendsto (fun i => ∫⁻ ω, gapSq (retainedTest B a b C (u i) l f ω)
      (retainedTest B a b C (v i) l f ω) ∂freeSource) atTop (𝓝 0) := by
  have huv := retained_product_limit B ha hab hb hC l hf hf' hu hv
  have huu := retained_product_limit B ha hab hb hC l hf hf' hu hu
  have hvv := retained_product_limit B ha hab hb hC l hf hf' hv hv
  have hd : retainedTarget a b C l f ≤ retainedBudget a b C l := by
    apply le_of_tendsto huv
    filter_upwards [within_barrier hu l,within_barrier hv l] with i hi hj
    exact retained_product_bound B ha hab hi.1 hj.1 hi.2 hj.2 C hf hf'
  have he := (hd.trans_lt (retainedBudget_lt hC hb l)).ne
  have hz := ENNReal.Tendsto.sub (huu.add hvv) (huv.add huv)
    (Or.inl (ENNReal.add_ne_top.mpr ⟨he,he⟩))
  rw [tsub_self] at hz
  apply hz.congr'
  filter_upwards [within_barrier hu l,within_barrier hv l] with i hi hj
  exact (retained_gap B ha hab hb hC hi.1 hi.2 hj.1 hj.2 hf hf').symm

theorem retained_mean_distance (ha : 0 < a) (hab : a < b) (hb : rate a b < 1)
    (hC : 0 ≤ C) (l : ℕ) (hf : Measurable f) (hf' : ∀ x, f x ≤ 1)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[>] 0)) :
    Tendsto (fun i => ∫⁻ ω, edist (retainedTest B a b C (u i) l f ω).toReal
      (retainedTest B a b C (v i) l f ω).toReal ∂freeSource) atTop (𝓝 0) := by
  rw [← limsup_zero]
  apply le_antisymm _ (zero_le _)
  have hpos := ENNReal.tendsto_ofReal
    (show Tendsto (fun n => (scale n)⁻¹) atTop (𝓝 0) from scale_top.inv_tendsto_atTop)
  rw [ENNReal.ofReal_zero] at hpos
  apply ge_of_tendsto hpos
  apply Eventually.of_forall
  intro n
  let ε := (scale n)⁻¹
  have hp : 0 < ε := inv_pos.mpr (scale_pos _)
  have hz := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ε⁻¹)
    (retained_mean_square B ha hab hb hC l hf hf' hu hv) (Or.inr ENNReal.ofReal_ne_top)
  have he := (hz.const_add (ENNReal.ofReal ε)).limsup_eq
  rw [mul_zero,add_zero] at he
  apply le_trans _ he.le
  refine limsup_le_limsup ?_
  apply Eventually.of_forall
  intro i
  have h := lintegral_mono (μ := freeSource) (fun ω =>
    dist_estimate (retainedTest B a b C (u i) l f ω) (retainedTest B a b C (v i) l f ω) hp)
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  exact h

end DiskDet.Semicircle
end
