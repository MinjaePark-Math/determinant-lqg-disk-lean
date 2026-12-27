import DiskDet.JointModes
import DiskDet.TranslationDensity

/-! # Remainder estimates on a disk satisfying the boundary translation formula
There is no assumed independence of discarded harmonic coordinates. The only
independence used in the construction is that of the bulk Gaussian sequence. -/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 950000
namespace DiskDet.Sobolev
noncomputable section
namespace Change
open SequenceLaw Readout ModeChange ModeChange.TranslationTail Gaussian
open HarmonicMass (planeMode)

variable (B : SmoothBasis)
variable {P : Measure State} [IsProbabilityMeasure P] {a : Charges} {ζ : ℂ} {r : ℝ}

def centeredSample (z : Sample) := Readout.field id (bulk B.e) z.1 +
  observe (Readout.field id planeMode z.2.1)

theorem measurable_centeredSample : Measurable (centeredSample B) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology Plain := Lp.SecondCountableTopology
  letI : MeasurableSpace Plain := borel _
  letI : BorelSpace Plain := ⟨rfl⟩
  exact ((measurable_field id _).comp measurable_fst).add
    (observe.continuous.measurable.comp ((measurable_field id _).comp
      (measurable_fst.comp measurable_snd)))

def evalBlock {n k : ℕ} (x : Block n k) : H0 :=
  (∑ i : Fin n, x.1 i • bulk B.e i.val) + observe (∑ i : Fin k, x.2 i • planeMode i.val)

theorem measurable_evalBlock {n k : ℕ} : Measurable (evalBlock (n := n) (k := k) B) := by
  unfold evalBlock
  fun_prop

theorem evalBlock_head (n m : ℕ) (z : Sample) :
    evalBlock B (head n m z) =
      partialSum (bulk B.e) n z.1 + observe (partialSum planeMode (2*m) z.2.1) := by
  unfold evalBlock head firstModes partialSum
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]

def rate (a : Charges) := speed a.r a.β

structure Admissible (P : Measure State) (a : Charges) (ζ : ℂ) (r : ℝ) : Prop where
  hζ : IsPrimitiveRoot ζ 3
  nonneg : 0 ≤ rate a
  law : Formula P ζ a.r (rate a) r

variable (d : Admissible P a ζ r)

omit [IsProbabilityMeasure P] in
theorem Admissible.unit (h : Admissible P a ζ r) : ‖ζ‖ = 1 :=
  h.hζ.norm'_eq_one (by decide)

theorem Admissible.converges (h : Admissible P a ζ r) :
    ∀ᵐ w ∂P, HasSum (fun j => w.1 j • planeMode j) (Readout.field id planeMode w.1) := by
  filter_upwards [(h.law.conditional_tail h.unit a.hr h.nonneg 0).1] with w hw
  have he : Readout.field id planeMode w.1 = _ := hw.tendsto_sum_nat.limUnder_eq
  rw [he]
  exact hw

def harmonicHead (d : Admissible P a ζ r) (m : ℕ) :
    Translation (sampleLaw a.q P) (2*m) :=
  liftTranslation a.q (d.law.translation (a := a) d.hζ rfl m)

theorem harmonic_control (d : Admissible P a ζ r) (m : ℕ) :
    (harmonicHead d m).Controlled (fun u => |r| * (rate a * boundaryNorm u)) :=
  lift_control (d.law.controlled (a := a) d.hζ rfl m d.nonneg)

theorem harmonic_correction (d : Admissible P a ζ r) (m : ℕ) :
    (harmonicHead d m).correction = expectedPower P (rate a) r := by
  rw [harmonicHead,lift_correction,d.law.correction_eq]

def positiveShift (d : Admissible P a ζ r) (n m j : ℕ) :
    Shift (sampleLaw a.q P) (head n m) (fun z => z.2.1 (j+2*m)) (momentCost a.r (rate a) r) :=
  liftShift (m := m) (d.law.law.positive d.unit a.hr d.nonneg measurable_coeff
    (j := j + 2*m) (by omega)) a.q n

def negativeShift (d : Admissible P a ζ r) (n m j : ℕ) :
    Shift (sampleLaw a.q P) (head n m) (fun z => -z.2.1 (j+2*m)) (momentCost a.r (rate a) r) :=
  liftShift (m := m) (d.law.law.negative d.unit a.hr d.nonneg measurable_coeff
    (j := j + 2*m) (by omega)) a.q n

def remainder (d : Admissible P a ζ r) (n m : ℕ) :
    Remainder (sampleLaw a.q P) m (head n m) (centeredSample B)
      (evalBlock B ∘ head n m) (momentCost a.r (rate a) r) (2 * ‖observe‖ ^ 2) where
  bulk := loss B n
  bulk_meas := by
    have := measurable_field id (bulk B.e)
    unfold loss partialSum
    fun_prop
  independent := loss_independent B a.hq n m
  x k z := z.2.1 (2*k + 2*m)
  y k z := z.2.1 (2*k+1 + 2*m)
  mx k := (measurable_coeff _).comp measurable_snd
  my k := (measurable_coeff _).comp measurable_snd
  dx k := positiveShift d n m (2*k)
  ex k := negativeShift d n m (2*k)
  dy k := positiveShift d n m (2*k+1)
  ey k := negativeShift d n m (2*k+1)
  compare := by
    unfold sampleLaw
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae d.converges] with z hz
    rw [Function.comp_apply,evalBlock_head]
    exact HarmonicMass.projection_compare observe m (fun j (w : Sample) => w.2.1 j) z hz
      (field id (bulk B.e) z.1) (partialSum (bulk B.e) n z.1)

/-- Data for 4.8 indexed by the two independently diverging cutoffs. -/
def diskData (d : Admissible P a ζ r) :
    DiskData (sampleLaw a.q P) a (centeredSample B) (ι := ℕ × ℕ) Prod.fst Prod.snd
      (fun _ => evalBlock B) where
  harmonic i := harmonicHead d i.2
  gaussian _ := rfl
  cost _ u := |r| * (rate a * boundaryNorm u)
  control i := harmonic_control d i.2
  bulk i := firstModes i.1 ∘ Prod.fst
  mBulk i := (measurable_firstModes _).comp measurable_fst
  lawBulk i := by
    rw [sampleLaw,← Measure.map_map (measurable_firstModes _) measurable_fst,
      Measure.map_fst_prod,measure_univ,one_smul]
    exact gaussian_prefix_law i.1 a.q 0
  indep i := indepFun_prod (measurable_firstModes i.1)
    ((measurable_firstModes _).comp measurable_fst)
  B := momentCost a.r (rate a) r
  C := 2 * ‖observe‖ ^ 2
  rem i := remainder B d i.1 i.2

theorem diskData_loss (d : Admissible P a ζ r) :
    Tendsto (fun i => ∫⁻ z, ((diskData B d).rem i).bulk z ∂sampleLaw a.q P)
      atTop (𝓝 0) :=
  (loss_limit (P := P) B a.hq).comp
    (tendsto_atTop.mpr fun n => (eventually_ge_atTop (n,n)).mono fun _ h => h.1)

end Change

end
end DiskDet.Sobolev
