import DiskDet.StripGridLimit

/-! The winning event is measurable. Its past and future constraints are evaluated relative to the same grid point. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)


local notation "Ω" => FreeSample
variable {a r : ℝ}

namespace Contest
variable {H : ℝ → ℝ} {i j : ℤ} {n : ℕ} {T R : ℝ}


def record (n : ℕ) : Set Motion :=
  {f | (∀ j : ℤ, f (tick n j) ≤ 0) ∧ (∀ j : ℤ, j < 0 → f (tick n j) < 0)}

theorem record_meas (n : ℕ) : MeasurableSet (record n) := by
  have h : record n = (⋂ j : ℤ, {f : Motion | f (tick n j) ≤ 0}) ∩
      (⋂ j : ℤ, ⋂ (_ : j < 0), {f : Motion | f (tick n j) < 0}) := by
    ext f
    simp [record]
  rw [h]
  exact (MeasurableSet.iInter fun _ => measurableSet_le (continuous_eval_const _).measurable
    measurable_const).inter (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt (continuous_eval_const _).measurable measurable_const)

theorem record_iff (f : Motion) (a : ℝ) (n : ℕ) (i : ℤ) :
    viewAt a f (tick n i) ∈ record n ↔ Wins (level a f) n i := by
  simp only [record,mem_setOf_eq,viewAt,ContinuousMap.coe_mk,← tick_add,sub_nonpos,sub_neg]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨fun j => by simpa using h (j-i),
      fun j hj => by simpa using k (j-i) (sub_neg.mpr hj)⟩
  rintro ⟨h,k⟩
  exact ⟨fun j => h _,fun j hj => k _ (by omega)⟩

theorem view_meas (a b : ℝ) : Measurable (fun f => viewAt a f b) := by
  apply eval_embed.measurable_comp_iff.mp
  exact measurable_pi_lambda _ fun i =>
    (level_meas (a := a) (measurable_const (a := (i:ℝ)+b))).sub
      (level_meas (a := a) (measurable_const (a := b)))

theorem view_cont (a : ℝ) (f : Motion) : Continuous (viewAt a f) := by
  have hc : Continuous (level a f) := f.continuous.sub (continuous_const.mul continuous_abs)
  let V := (⟨fun z : ℝ × ℝ => level a f (z.2+z.1) - level a f z.1,
    (hc.comp (continuous_snd.add continuous_fst)).sub (hc.comp continuous_fst)⟩ : C(ℝ × ℝ,ℝ))
  exact V.curry.continuous

def term (a : ℝ) (n : ℕ) (F : Motion → ℝ≥0∞) (b : ℝ) (f : Motion) :=
  ENNReal.ofReal (exp (drift a * level a f b)) * (record n).indicator F (viewAt a f b)

def tally (a : ℝ) (n : ℕ) (F : Motion → ℝ≥0∞) (f : Motion) :=
  ∑ i ∈ places n, term a n F (tick n i) f

theorem term_meas (a : ℝ) (n : ℕ) {F : Motion → ℝ≥0∞} (hf : Measurable F) (b : ℝ) :
    Measurable (term a n F b) :=
  (measurable_const.mul (level_meas (a := a) (measurable_const (a := b)))).exp.ennreal_ofReal.mul
    ((hf.indicator (record_meas n)).comp (view_meas a b))

theorem tally_meas (a : ℝ) (n : ℕ) {F : Motion → ℝ≥0∞} (hf : Measurable F) :
    Measurable (tally a n F) :=
  Finset.measurable_sum _ fun _ _ => term_meas a n hf _


end Contest
end DiskDet.DiameterGreen.Grid
