import DiskDet.RetainedSupport
import DiskDet.UnmodifiedBoundary

/-! # Eliminating exceptional shifts by countability -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace Retained
open SequenceLaw Gaussian Translation


open UnmodifiedBoundary

/-- Outside a countable set both signs of the shift miss the event. -/
theorem two_null {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {A : ℝ → Set X} (hm : ∀ t, MeasurableSet (A t))
    (hu : ∀ x, {t | x ∈ A t}.Subsingleton) :
    ∃ t, μ (A t) = 0 ∧ μ (A (-t)) = 0 := by
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro t s hts
    exact disjoint_left.mpr fun x hx hy => hts (hu x hx hy)
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) hm hd
  let S := {i | 0 < μ (A i)} ∪ Neg.neg '' {i | 0 < μ (A i)}
  have hn : volume S = 0 := (hc.union (hc.image Neg.neg)).measure_zero _
  have hs : S ≠ univ := by
    intro h
    rw [h,Real.volume_univ] at hn
    exact ENNReal.top_ne_zero hn
  obtain ⟨t,ht⟩ := Set.nonempty_compl.mpr hs
  refine ⟨t,le_zero_iff.mp (le_of_not_gt (fun h => ht (Or.inl h))),?_⟩
  exact le_zero_iff.mp (le_of_not_gt (fun h => ht (Or.inr ⟨-t,h,neg_neg t⟩)))

def horizontal (z : Boundary) := HarmonicMass.mode 0 z.val

theorem horiz_cont : Continuous horizontal :=
  (HarmonicMass.continuous_mode 0).comp continuous_subtype_val

theorem horiz_diff : ∃ z w, horizontal z ≠ horizontal w := by
  refine ⟨⟨1,by simp⟩,⟨-1,by simp⟩,?_⟩
  have h : 0 < Real.sqrt 2 := by positivity
  norm_num [horizontal,HarmonicMass.mode]
  linarith

def spin (s τ : ℝ) (w : ProbabilityMeasure Boundary) :=
  TranslationTail.tilted 1 (single 0 τ) s (0,w)

theorem spin_cont (s τ : ℝ) : Continuous (spin s τ) := by
  have hg : Continuous (fun p : ProbabilityMeasure Boundary => (s,((0 : Seq),p))) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hh := (continuous_tilted 1 (single 0 τ)).comp hg
  exact hh

theorem spin_tilt (s τ : ℝ) (w : ProbabilityMeasure Boundary) :
    Tilt horizontal (s*τ) w.toMeasure (spin s τ w).toMeasure := by
  let u := single 0 τ
  let c := (weighted s 1 u (0,w) univ)⁻¹
  have hc : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (total_mass s 1 u (0,w)).1
  have hp : 0 < c.toReal := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (total_mass s 1 u (0,w)).2) hc
  refine ⟨Real.log c.toReal, ?_⟩
  change c • weighted s 1 u (0,w) = (length (0,w)).withDensity _
  rw [weighted_apply, ← withDensity_smul' c _ hc]
  apply withDensity_congr_ae
  filter_upwards with z
  rw [Pi.smul_apply,smul_eq_mul,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le,
    Real.exp_log hp,ENNReal.ofReal_toReal hc]
  simp only [u,poly_single (show 0<2*(1:ℕ) by decide),mul_assoc,horizontal]

theorem spin_unique {s t : ℝ} (hst : s ≠ t) (w v : ProbabilityMeasure Boundary)
    [v.toMeasure.IsOpenPosMeasure] : {τ | spin s τ w = spin t τ v}.Subsingleton := by
  apply (exceptional_subsingleton (μ := v.toMeasure) horiz_cont horiz_diff hst w.toMeasure).anti
  intro τ hτ
  have h := spin_tilt s τ w
  rw [show spin s τ w = spin t τ v from hτ] at h
  rw [mem_setOf_eq,sub_mul,sub_eq_add_neg]
  exact (spin_tilt t τ v).trans (h.symm horiz_cont) horiz_cont

end Retained

end DiskDet.Sobolev.Change

