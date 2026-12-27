import DiskDet.UpperPinning

/-! Actual smooth approximants of the upper half-plane field. Each is
normalized by its own unit semicircle average. Convergence is simultaneous
on all compactly supported test densities. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.Upper
open Sobolev Semicircle
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 110000


open HarmonicEnergy

theorem poly_cont (a : ℕ → ℝ) (n : ℕ) :
    Continuous (polynomial (Finset.range n) a) :=
  continuous_finset_sum _ (fun j _ => continuous_const.mul (HarmonicMass.continuous_mode j))

theorem poly_rep (a : ℕ → ℝ) (n : ℕ) :
    Represents (polyImage a n) (polynomial (Finset.range n) a) := by
  intro t
  simp only [polyImage,map_sum,map_smul,harmonicImage,HarmonicMass.planeMode,read_plane,
    smul_eq_mul,polynomial,Finset.sum_mul,mul_assoc]
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul]
  exact fun j _ => (Chart.test_integrable (HarmonicMass.continuous_mode j).continuousOn t).const_mul _

variable (B : SmoothBasis) (u : FreeSample) (n : ℕ)

def finiteDisk (z : ℂ) :=
  (bulkTest B u n).val z + polynomial (Finset.range n) u.2 z

def finiteImage := observe (values (bulkTest B u n)) + polyImage u.2 n

theorem finite_rep : Represents (finiteImage B u n) (finiteDisk B u n) := by
  intro t
  simp only [finiteImage,map_add,← plane_values,read_plane,poly_rep u.2 n t,finiteDisk,add_mul]
  rw [integral_add (Chart.test_integrable (smooth _).continuous.continuousOn t)
    (Chart.test_integrable (poly_cont _ _).continuousOn t)]

def raw := finiteDisk B u n ∘ chart
def pinned (w : ℂ) := raw B u n w + -avg 0 1 (raw B u n)

theorem raw_good : Good 0 1 (raw B u n) :=
  (trace_good 0 one_pos _).add (poly_avg 0 one_pos u.2 (Finset.range n)).1

theorem pinned_zero : avg 0 1 (pinned B u n) = 0 := by
  unfold pinned
  rw [avg_add (raw_good B u n) (good_const _ _ _),avg_const,add_neg_cancel]

theorem pinned_read (t : TestH) :
    (∫ w in H, pinned B u n w * t.val w) =
      onUpper (finiteImage B u n + (-avg 0 1 (raw B u n)) • oneImage) t := by
  apply Eq.symm
  apply onUpper_represents (g := fun z => finiteDisk B u n z + -avg 0 1 (raw B u n))
  intro v
  have hc : Continuous (finiteDisk B u n) :=
    (smooth (bulkTest B u n)).continuous.add (poly_cont _ _)
  rw [map_add,map_smul,finite_rep B u n v,oneImage,read_plane,smul_eq_mul,← integral_const_mul,
    ← integral_add (Chart.test_integrable hc.continuousOn v)
      ((Chart.test_integrable (f := fun _ => 1) continuousOn_const v).const_mul _)]
  simp only [one_mul,add_mul]

theorem raw_joint :
    ∀ᵐ a ∂freeSource, Tendsto
      (fun k => (finiteImage B a k,avg 0 1 (raw B a k)))
      atTop (𝓝 (diskSample B a,fullMean B 0 1 a)) := by
  filter_upwards [bulk_joint B 0 one_pos,harmonic_joint 0 one_pos] with a hb hh
  have ha (k) : avg 0 1 (raw B a k) = avg 0 1 ((bulkTest B a k).val ∘ chart) +
      avg 0 1 (polynomial (Finset.range k) a.2 ∘ chart) :=
    avg_add (trace_good 0 one_pos _) (poly_avg 0 one_pos a.2 (Finset.range k)).1
  simp_rw [ha]
  exact hb.add hh

theorem pinned_limit :
    ∀ᵐ a ∂freeSource, ∀ t : TestH, Tendsto
      (fun k => ∫ w in H, pinned B a k w * t.val w) atTop (𝓝 (gff B a t)) := by
  filter_upwards [raw_joint B] with a ha
  intro t
  let F : H0 × ℝ → ℝ := fun p => readTest (lowerTest t) (p.1 + (-p.2) • oneImage)
  have hc : Continuous F := (readTest (lowerTest t)).continuous.comp
    (continuous_fst.add (continuous_snd.neg.smul continuous_const))
  have he : gff B a t = F (diskSample B a,fullMean B 0 1 a) := rfl
  rw [he]
  apply ((hc.tendsto (diskSample B a,fullMean B 0 1 a)).comp ha).congr'
  exact Eventually.of_forall fun k => (pinned_read B a k t).symm

end DiskDet.Upper
