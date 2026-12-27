import DiskDet.SemicircleCrossLimit

/-! # Fatou lower bound for the mixed moment on compact boundary intervals -/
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

variable {f : ℝ → ℝ≥0∞} {u : ℕ → ℝ} {m : ℕ → ℕ}

def radialRetained (a b : ℝ) (l n : ℕ) (p : ℝ × Ω) :=
  G a b l n p.2.2 (edge p.1)

theorem radialRetained_meas (a b : ℝ) (l n : ℕ) : Measurable (radialRetained a b l n) :=
  by
    have h : Measurable (fun p : ℝ × Ω => (p.2.2,edge p.1)) :=
      (measurable_snd.comp measurable_snd).prodMk (edge_cont.measurable.comp measurable_fst)
    have hg := (Gmeas a b l n).comp h
    simp only [Function.comp_def,Function.uncurry] at hg
    unfold radialRetained
    exact hg

def radialSegment (a b C : ℝ) (l n : ℕ) (f : ℝ → ℝ≥0∞) (ω : Ω) :=
  ∫⁻ x, radialRetained a b l n (x,ω) * f x ∂segment C

theorem radialSegment_meas (a b C : ℝ) (l n : ℕ) (hf : Measurable f) :
    Measurable (radialSegment a b C l n f) :=
  ((radialRetained_meas a b l n).mul (hf.comp measurable_fst)).lintegral_prod_left'

theorem crossRetained_meas (hr : 0 < r) (a b : ℝ) (l n : ℕ) :
    Measurable (fun p : Pairs => crossRetained B a b p.1 p.2 r l n) := by
  have hm : Measurable (fun p : Pairs × Ω =>
      retained B a b r l (p.1.1,p.2) * radialRetained a b l n (p.1.2,p.2)) :=
    ((retained_meas B hr a b l).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((radialRetained_meas a b l n).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact hm.lintegral_prod_right'

theorem cross_product (hr : 0 < r) (a b C : ℝ) (l n : ℕ) (hf : Measurable f) (hf' : ∀ x, f x ≤ 1) :
    (∫⁻ ω, retainedTest B a b C r l f ω * radialSegment a b C l n f ω ∂freeSource) =
      ∫⁻ p, crossRetained B a b p.1 p.2 r l n * (f p.1 * f p.2) ∂area C :=
  weighted_product freeSource (segment C) _ _ (retained_meas B hr a b l)
    (radialRetained_meas a b l n) hf hf'

/-- Positivity gives the direction needed for the square of the difference.
No upper estimate on a mixed near-diagonal integral is required. -/
theorem retainedTarget_le_cross (ha : 0 < a) (hab : a < b) (C : ℝ) (l : ℕ)
    (hf : Measurable f) (hf' : ∀ x, f x ≤ 1)
    (hp : ∀ i, 0 < u i) (hu : Tendsto u atTop (𝓝[>] 0)) (hm : Tendsto m atTop atTop) :
    retainedTarget a b C l f ≤ liminf (fun i => ∫⁻ ω,
      retainedTest B a b C (u i) l f ω * radialSegment a b C l (m i) f ω ∂freeSource) atTop := by
  have he (i) := cross_product B (hp i) a b C l (m i) hf hf'
  simp_rw [he]
  let F := fun i (p : Pairs) => crossRetained B a b p.1 p.2 (u i) l (m i) * (f p.1 * f p.2)
  have hF (i) : Measurable (F i) :=
    (crossRetained_meas B (hp i) a b l (m i)).mul
      ((hf.comp measurable_fst).mul (hf.comp measurable_snd))
  apply le_trans _ (lintegral_liminf_le (μ := area C) hF)
  apply lintegral_mono_ae
  filter_upwards [good_pair C] with p h
  have hc : f p.1 * f p.2 ≠ ⊤ :=
    ne_of_lt ((mul_le_one' (hf' _) (hf' _)).trans_lt ENNReal.one_lt_top)
  exact (ENNReal.Tendsto.mul_const (crossRetained_limit B ha hab l h.2.2 hu hm)
    (Or.inr hc)).liminf_eq.ge

end DiskDet.Semicircle
end
