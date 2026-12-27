import DiskDet.StripSurvivalKernel

/-! A deterministic cut of the drifted half-path in the topology of continuous functions. -/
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


open Direction

namespace Crossing
variable {f : Motion} {d x t : ℝ} {k l : ℕ}

def history (t : ℝ) (f : Motion) : Motion where
  toFun r := f (min |r| t)
  continuous_toFun := f.continuous.comp (continuous_abs.min continuous_const)

def restart (t : ℝ) := plus ∘ recut t

theorem history_meas (t : ℝ) : Measurable (history t) :=
  eval_embed.measurable_comp_iff.mp (measurable_pi_lambda _ fun i =>
    (continuous_eval_const (min |(i:ℝ)| t)).measurable)

theorem restart_meas (t : ℝ) : Measurable (restart t) := plus_meas.comp (recut_meas t)

def before (a t : ℝ) (g : Motion) : Motion where
  toFun r := g (t - min |r| t) - g t - drift a * min |r| t
  continuous_toFun := ((g.continuous.comp (continuous_const.sub (continuous_abs.min
    continuous_const))).sub continuous_const).sub
      (continuous_const.mul (continuous_abs.min continuous_const))

theorem before_meas (a t : ℝ) : Measurable (before a t) :=
  eval_embed.measurable_comp_iff.mp (measurable_pi_lambda _ fun i =>
    ((continuous_eval_const (t - min |(i:ℝ)| t)).measurable.sub
      (continuous_eval_const t).measurable).sub measurable_const)

def splitAt (t : ℝ) (f : Motion) := (history t f,restart t f)

def pieces (a t : ℝ) (f : Motion) := (before a t (minus f),sink a (plus f))

theorem pieces_meas (a t : ℝ) : Measurable (pieces a t) :=
  ((before_meas a t).comp minus_meas).prodMk ((sink_meas a).comp plus_meas)

theorem split_eq (a : ℝ) (ht : 0 ≤ t) :
    splitAt t ∘ (plus ∘ origin A a) =ᵐ[freeSource] pieces a t ∘ (recut t ∘ path A) := by
  filter_upwards [path_zero A] with ω hω
  apply Prod.ext
  · apply ContinuousMap.ext
    intro r
    have hm : 0 ≤ min |r| t := le_min (abs_nonneg _) ht
    have hh : 0 ≤ t - min |r| t := sub_nonneg.mpr (min_le_right _ _)
    simp only [Function.comp_apply,splitAt,history,plus,origin,height,pieces,before,minus,recut,
      ContinuousMap.coe_mk,abs_of_nonneg hm,abs_of_nonneg ht,abs_of_nonneg hh,
      neg_sub,sub_add_cancel,neg_add_cancel,hω]
    ring
  apply ContinuousMap.ext
  intro r
  have hm : 0 ≤ |r| + t := add_nonneg (abs_nonneg _) ht
  simp only [Function.comp_apply,splitAt,restart,plus,origin,height,pieces,sink,level,recut,
    ContinuousMap.coe_mk,abs_of_nonneg hm,abs_of_nonneg ht,abs_abs]
  ring

theorem split_law (a : ℝ) (ht : 0 ≤ t) :
    (process A a).map (splitAt t) = freeSource.map (pieces a t ∘ path A) := by
  have hm : Measurable (splitAt t) := (history_meas t).prodMk (restart_meas t)
  rw [process,Measure.map_map hm (plus_meas.comp (origin_meas A a)),Measure.map_congr
    (split_eq A a ht),← Measure.map_map (pieces_meas a t) ((recut_meas t).comp (path_meas A)),
    recut_law,Measure.map_map (pieces_meas a t) (path_meas A)]

theorem split_fst (a : ℝ) (ht : 0 ≤ t) :
    freeSource.map (before a t ∘ backward A) = (process A a).map (history t) := by
  have hm : Measurable (splitAt t) := (history_meas t).prodMk (restart_meas t)
  have h := congrArg (Measure.map Prod.fst) (split_law A a ht)
  rw [Measure.map_map measurable_fst hm,Measure.map_map measurable_fst
    ((pieces_meas a t).comp (path_meas A))] at h
  exact h.symm

theorem split_snd (a : ℝ) : freeSource.map (sink a ∘ forward A) = process A a := by
  have he : plus ∘ origin A a = sink a ∘ forward A := by
    funext ω
    apply ContinuousMap.ext
    intro t
    simp only [Function.comp_apply,plus,origin,height,sink,level,forward,ContinuousMap.coe_mk,abs_abs]
  rw [process,he]

theorem split_product (a : ℝ) (ht : 0 ≤ t) :
    (process A a).map (splitAt t) = ((process A a).map (history t)).prod (process A a) := by
  have hi := (independent_halves A).symm.comp (before_meas a t) (sink_meas a)
  have h := (indepFun_iff_map_prod_eq_prod_map_map
    ((before_meas a t).comp (backward_meas A)).aemeasurable
    ((sink_meas a).comp (forward_meas A)).aemeasurable).mp hi
  rw [split_fst A a ht,split_snd] at h
  rw [split_law A a ht]
  exact h

theorem time_add (n k l : ℕ) : time n (k+l) = time n k + time n l := by
  simp [time,add_div]

theorem split_safe (n k : ℕ) (f : Motion) :
    f ∈ safe n 0 ↔ history (time n k) f ∈ safe n 0 ∧
      restart (time n k) f ∈ safe n (-(history (time n k) f (time n k))) := by
  have hh (l : ℕ) : history (time n k) f (time n l) =
      f (min (time n l) (time n k)) := by
    simp only [history,ContinuousMap.coe_mk,abs_of_nonneg (time_nn n l)]
  have hr (l : ℕ) : restart (time n k) f (time n l) = f (time n (l+k)) - f (time n k) := by
    simp only [restart,Function.comp_apply,recut,plus,ContinuousMap.coe_mk,
      abs_of_nonneg (time_nn n l),time_add]
  constructor
  · intro h
    constructor
    · intro l
      rw [hh]
      rcases le_total l k with he|he
      · rw [min_eq_left ((time_mono n).monotone he)]
        exact h _
      rw [min_eq_right ((time_mono n).monotone he)]
      exact h _
    intro l
    rw [hr,hh,min_self]
    linarith [h (l+k)]
  rintro ⟨h,g⟩ l
  rcases le_total l k with hl|hl
  · have he := h l
    rwa [hh,min_eq_left ((time_mono n).monotone hl)] at he
  have he := g (l-k)
  rw [hr,Nat.sub_add_cancel hl,hh,min_self] at he
  linarith

def accept (n : ℕ) (t : ℝ) : Set (Motion × Motion) :=
  {z | z.2 ∈ safe n (-z.1 t)}

theorem accept_meas (n : ℕ) (t : ℝ) : MeasurableSet (accept n t) := by
  change MeasurableSet {z : Motion × Motion | ∀ l, z.2 (time n l) ≤ -z.1 t}
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun _ =>
    measurableSet_le ((continuous_eval_const _).measurable.comp measurable_snd)
      ((continuous_eval_const _).measurable.comp measurable_fst).neg

def through (n : ℕ) (t : ℝ) := (Prod.fst ⁻¹' safe n 0) ∩ accept n t

theorem through_meas (n : ℕ) (t : ℝ) : MeasurableSet (through n t) :=
  ((safe_meas _ _).preimage measurable_fst).inter (accept_meas _ _)

theorem through_eq (n k : ℕ) :
    splitAt (time n k) ⁻¹' through n (time n k) = future n := by
  rw [← safe_zero]
  exact Set.ext fun f => (split_safe n k f).symm

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
