import DiskDet.SequenceLaw

/-! Theorem 1.4(i), in energy coordinates. The two Gaussian blocks are infinite.
The third coordinate has an infinite exponential measure. The anomaly formula
is used in the definition of the two determinant factors. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiskDet.TwoCharge
open Gaussian SequenceLaw
noncomputable section

abbrev Seq := ℕ → ℝ
abbrev Sample := (Seq × Seq) × ℝ

def constantLaw (b : ℝ) : Measure ℝ :=
  volume.withDensity fun u => ENNReal.ofReal (Real.exp (-(b ^ 2) * u))

def reference (p b : ℝ) : Measure Sample :=
  ((source p).prod (source b)).prod (constantLaw b)

/-- Relative determinant of the harmonic projection plus its constant, by (cutoff-det). -/
def harmonicDet {k : ℕ} (h : Fin k → ℝ) (u : ℝ) : ℝ :=
  Real.exp (-energy h / 6 - u / 3)

/-- The literal two determinant powers in (tilt). Here p,q are bulk charges
and b,d are boundary charges, in source and target order respectively. -/
def tilt (N M : ℕ) (p q b d : ℝ) (z : Sample) : ℝ≥0∞ :=
  ENNReal.ofReal ((q / p) ^ N * (d / b) ^ (2*M) *
    anomaly (firstModes N z.1.1) ^ (3 * (q^2-p^2)) *
    harmonicDet (firstModes (2*M) z.1.2) z.2 ^ (3 * (d^2-b^2)))

def exponentialRatio (b d u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((b^2-d^2) * u))

theorem constant_change (b d : ℝ) :
    (constantLaw b).withDensity (exponentialRatio b d) = constantLaw d := by
  unfold constantLaw exponentialRatio
  rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext u
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

theorem factor_tilt (N M : ℕ) {p q b d : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (hd : 0 < d) (z : Sample) :
    tilt N M p q b d z =
      (cutoff N p q z.1.1 * cutoff (2*M) b d z.1.2) * exponentialRatio b d z.2 := by
  unfold tilt cutoff exponentialRatio harmonicDet
  rw [scalar_likelihood, scalar_likelihood]
  unfold anomaly
  simp only [← Real.exp_mul]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show ∀ x u : ℝ, (-x / 6 - u / 3) * (3 * (d^2-b^2)) =
      -x / 6 * (3 * (d^2-b^2)) + (b^2-d^2)*u by intros; ring, Real.exp_add]
  ring

theorem cutoff_measurable (n : ℕ) (p q : ℝ) : Measurable (cutoff n p q) := by
  unfold cutoff likelihood ratio firstModes
  fun_prop

theorem tilt_measurable (N M : ℕ) {p q b d : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (hd : 0 < d) :
    Measurable (tilt N M p q b d) := by
  simp_rw [funext (factor_tilt N M hp hq hb hd)]
  exact (((cutoff_measurable _ _ _).comp (measurable_fst.comp measurable_fst)).mul
    ((cutoff_measurable _ _ _).comp (measurable_snd.comp measurable_fst))).mul
      ((show Measurable (exponentialRatio b d) by unfold exponentialRatio; fun_prop).comp
        measurable_snd)

local instance (q : ℝ) : IsProbabilityMeasure (source q) := by unfold source; infer_instance
local instance (n : ℕ) (p q : ℝ) : IsProbabilityMeasure (mixed n p q) := by
  unfold mixed
  infer_instance
local instance (b : ℝ) : SFinite (constantLaw b) := by unfold constantLaw; infer_instance

/-- All retained coefficients change law, the tails keep their original laws,
and the independent constant has the target exponent. This includes zero cutoffs. -/
theorem weighted_reference (N M : ℕ) {p q b d : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (hd : 0 < d) :
    (reference p b).withDensity (tilt N M p q b d) =
      ((mixed N p q).prod (mixed (2*M) b d)).prod (constantLaw d) := by
  have hc : Measurable (exponentialRatio b d) := by unfold exponentialRatio; fun_prop
  have hm : Measurable (fun z : Seq × Seq => cutoff N p q z.1 * cutoff (2*M) b d z.2) :=
    ((cutoff_measurable _ _ _).comp measurable_fst).mul ((cutoff_measurable _ _ _).comp measurable_snd)
  rw [← weighted_sequence hp hq, ← weighted_sequence hb hd, ← constant_change b d,
    prod_withDensity (cutoff_measurable _ _ _) (cutoff_measurable _ _ _),
    prod_withDensity hm hc]
  rw [funext (factor_tilt N M hp hq hb hd)]
  rfl

theorem mixed_head (N : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (mixed N p q).map (firstModes N) = (source q).map (firstModes N) := by
  rw [← transport_law N hp hq, ← full_transport_law hp hq,
    Measure.map_map (measurable_firstModes N) (measurable_transport _ _ _),
    Measure.map_map (measurable_firstModes N) (by fun_prop)]
  congr 1
  funext x i
  simp [firstModes, transport, i.isLt]

def retained (N M : ℕ) : Sample → ((Fin N → ℝ) × (Fin (2*M) → ℝ)) × ℝ :=
  Prod.map (Prod.map (firstModes N) (firstModes (2*M))) id

/-- Joint equality of measures for both projections and the additive constant. -/
theorem retained_law (N M : ℕ) {p q b d : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (hd : 0 < d) :
    ((reference p b).withDensity (tilt N M p q b d)).map (retained N M) =
      (reference q d).map (retained N M) := by
  have hm := (measurable_firstModes N).prodMap (measurable_firstModes (2*M))
  rw [weighted_reference N M hp hq hb hd, reference, retained,
    ← Measure.map_prod_map _ _ hm measurable_id, ← Measure.map_prod_map _ _ hm measurable_id,
    ← Measure.map_prod_map _ _ (measurable_firstModes _) (measurable_firstModes _),
    ← Measure.map_prod_map _ _ (measurable_firstModes _) (measurable_firstModes _),
    mixed_head _ hp hq, mixed_head _ hb hd]

end
end DiskDet.TwoCharge
