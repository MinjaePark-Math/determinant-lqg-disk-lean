import DiskDet.SequenceLaw
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! A common Borel field reconstruction. Finite coordinate changes have their literal finite-series effect. -/

open Filter MeasureTheory Topology
open scoped BigOperators
namespace DiskDet.Readout
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def partialSum (v : ℕ → E) (n : ℕ) (x : ℕ → ℝ) : E := ∑ j ∈ Finset.range n, x j • v j

def scale (a : ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ := a * x j

def splice (a b : ℝ) (n : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < n then b * x j else a * x j

def field (s : ℕ → ℕ) (v : ℕ → E) (x : ℕ → ℝ) : E :=
  limUnder atTop (fun n => partialSum v (s n) x)

theorem measurable_field [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] (s : ℕ → ℕ) (v : ℕ → E) : Measurable (field s v) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  apply Measurable.stronglyMeasurable
  unfold partialSum
  fun_prop

theorem partialSum_scale (v : ℕ → E) (a : ℝ) (n : ℕ) (x : ℕ → ℝ) :
    partialSum v n (scale a x) = a • partialSum v n x := by
  simp [partialSum, scale, Finset.smul_sum, mul_smul]

theorem partialSum_splice (v : ℕ → E) (a b : ℝ) (n m : ℕ) (hn : n ≤ m) (x : ℕ → ℝ) :
    partialSum v m (splice a b n x) = a • partialSum v m x + (b-a) • partialSum v n x := by
  induction m, hn using Nat.le_induction with
  | base =>
    have h : partialSum v n (splice a b n x) = partialSum v n (scale b x) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [splice, scale, Finset.mem_range.mp hj]
    rw [h, partialSum_scale, sub_smul]
    abel
  | succ m hm ih =>
    simp only [partialSum, Finset.sum_range_succ] at ih ⊢
    rw [ih]
    simp [splice, Nat.not_lt.mpr hm, mul_smul, smul_add]
    abel

theorem field_splice (s : ℕ → ℕ) (hs : StrictMono s) (v : ℕ → E) (x : ℕ → ℝ) {z : E}
    (hz : Tendsto (fun n => partialSum v (s n) x) atTop (𝓝 z))
    (a b : ℝ) (n : ℕ) :
    field s v (splice a b n x) = a • z + (b-a) • partialSum v n x := by
  apply Tendsto.limUnder_eq
  apply ((hz.const_smul a).add (tendsto_const_nhds (x := (b-a) • partialSum v n x))).congr'
  filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop n)] with m hm
  exact (partialSum_splice v a b n (s m) hm x).symm

theorem field_scale (s : ℕ → ℕ) (v : ℕ → E) (x : ℕ → ℝ) {z : E}
    (hz : Tendsto (fun n => partialSum v (s n) x) atTop (𝓝 z)) (a : ℝ) :
    field s v (scale a x) = a • z := by
  apply Tendsto.limUnder_eq
  simpa only [partialSum_scale] using hz.const_smul a

theorem weighted_splice_law (n : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (SequenceLaw.source p).withDensity (SequenceLaw.cutoff n p q) =
      (SequenceLaw.source 1).map (splice (1/p) (1/q) n) := by
  have hm : Measurable (scale (1/p)) := by unfold scale; fun_prop
  rw [SequenceLaw.weighted_sequence hp hq, ← SequenceLaw.transport_law n hp hq]
  conv_lhs => rw [← SequenceLaw.full_transport_law (by norm_num : 0 < (1:ℝ)) hp]
  change ((SequenceLaw.source 1).map (scale (1/p))).map _ = _
  rw [Measure.map_map (SequenceLaw.measurable_transport n p q) hm]
  congr 1
  funext x j
  change (if j < n then p / q * (1/p * x j) else 1/p * x j) = _
  by_cases hj : j < n <;> simp [hj, splice]
  field_simp

end
end DiskDet.Readout
