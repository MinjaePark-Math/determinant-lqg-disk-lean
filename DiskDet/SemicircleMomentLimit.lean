import DiskDet.SemicirclePassLimit

/-! # A common mixed second moment for retained semicircle approximations -/
open MeasureTheory Filter Topology Set Real
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Semicircle
open HarmonicMass Sobolev Sobolev.Chart UniformEmbedding Barrier
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 110000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local notation "Seq" => ℕ → ℝ
local notation "J" => Bool × ℕ
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open HarmonicKernel
open scoped ComplexConjugate
variable {a b x y : ℝ} {u v : ℕ → ℝ}

local instance (C : ℝ) : IsFiniteMeasure (area C) := by unfold area; infer_instance
variable {C : ℝ} (B : SmoothBasis) {f : ℝ → ℝ≥0∞}

def retainedTarget (a b C : ℝ) (l : ℕ) (f : ℝ → ℝ≥0∞) :=
  ∫⁻ p, correlation a b l (edge p.1) (edge p.2) * (f p.1 * f p.2) ∂area C

theorem retained_limit_small (ha : 0 < a) (hab : a < b) (hb : rate a b < 1)
    (hC : 0 ≤ C) (l : ℕ) (hf : Measurable f) (hf' : ∀ x, f x ≤ 1)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[>] 0))
    (hp : ∀ n, 0 < u n ∧ u n ≤ delta l) (hq : ∀ n, 0 < v n ∧ v n ≤ delta l) :
    Tendsto (fun n => ∫⁻ ω,
      retainedTest B a b C (u n) l f ω * retainedTest B a b C (v n) l f ω ∂freeSource)
      atTop (𝓝 (retainedTarget a b C l f)) := by
  have he (n) := retained_product B (hp n).1 (hq n).1 a b C l hf hf'
  simp_rw [he]
  apply tendsto_of_subseq_tendsto
  intro m hm
  obtain ⟨k,hk,hd⟩ := dirPair_subseq C (u := u ∘ m) (v := v ∘ m)
    (fun n => (hp (m n)).1) (fun n => (hq (m n)).1) (hu.comp hm)
  refine ⟨k,?_⟩
  have ht := hm.comp hk.tendsto_atTop
  unfold retainedTarget
  refine tendsto_lintegral_of_dominated_convergence
    (fun p => ENNReal.ofReal (retainedMajor a b C l p)) ?_ ?_ (retainedBudget_lt hC hb l).ne ?_
  · intro i
    exact (retainedKernel_meas B (hp _).1 (hq _).1 a b l).mul
      ((hf.comp measurable_fst).mul (hf.comp measurable_snd))
  · intro i
    filter_upwards [retained_bound B ha hab (hp (m (k i))).1 (hq (m (k i))).1
      (hp (m (k i))).2 (hq (m (k i))).2 C] with p h
    exact (mul_le_of_le_one_right' (mul_le_one' (hf' _) (hf' _))).trans h
  · filter_upwards [hd,good_pair C] with p h hp'
    exact ENNReal.Tendsto.mul_const (retainedKernel_limit B ha hab l hp'.2.2 (hu.comp ht)
      (hv.comp ht) (fun i => (hp (m (k i))).1) (fun i => (hq (m (k i))).1) h)
      (Or.inr (ne_of_lt ((mul_le_one' (hf' _) (hf' _)).trans_lt ENNReal.one_lt_top)))

theorem within_barrier (hu : Tendsto u atTop (𝓝[>] 0)) (l : ℕ) :
    ∀ᶠ n in atTop, 0 < u n ∧ u n ≤ delta l :=
  (hu.eventually self_mem_nhdsWithin).and
    ((tendsto_nhdsWithin_iff.mp hu).1.eventually (ge_mem_nhds (delta_pos l)))

theorem retained_product_limit (ha : 0 < a) (hab : a < b) (hb : rate a b < 1)
    (hC : 0 ≤ C) (l : ℕ) (hf : Measurable f) (hf' : ∀ x, f x ≤ 1)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[>] 0)) :
    Tendsto (fun n => ∫⁻ ω,
      retainedTest B a b C (u n) l f ω * retainedTest B a b C (v n) l f ω ∂freeSource)
      atTop (𝓝 (retainedTarget a b C l f)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((within_barrier hu l).and (within_barrier hv l))
  apply (tendsto_add_atTop_iff_nat N).mp
  exact retained_limit_small B ha hab hb hC l hf hf'
    ((tendsto_add_atTop_iff_nat N).mpr hu) ((tendsto_add_atTop_iff_nat N).mpr hv)
    (fun i => (hN (i+N) (by omega)).1) (fun i => (hN (i+N) (by omega)).2)

end DiskDet.Semicircle
end
