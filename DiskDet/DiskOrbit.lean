import DiskDet.DiskHaar
import DiskDet.WeylMeasurable

/-! # Quantum disks as Weyl orbits, with the quotient sigma algebra

The representative is a set-theoretic choice. Only the quotient map
and the orbit integral of each measurable test must be measurable.
-/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

open UniformEmbedding
open scoped ENNReal
namespace Chart

theorem change_mul (w : H0) (a b : Chart) :
    change (change w a) b = change w (a*b) := weyl_mul _ _ _

theorem change_one (w : H0) : change w 1 = w := weyl_one _

def sameDisk : Setoid H0 where
  r x y := ∃ b : Chart, change x b = y
  iseqv := by
    constructor
    · exact fun x => ⟨1, change_one x⟩
    · rintro x _ ⟨a,rfl⟩
      exact ⟨a⁻¹,by rw [change_mul,mul_inv_cancel,change_one]⟩
    · rintro x _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨a*b,(change_mul x a b).symm⟩

abbrev Disk := Quotient sameDisk
def forget : H0 → Disk := Quotient.mk''
def sectionField : Disk → H0 := Quotient.out

theorem measurable_forget : Measurable forget := measurable_quotient_mk''

theorem forget_eq (u v : H0) : forget u = forget v ↔ ∃ b : Chart, change u b = v :=
  ⟨Quotient.exact,@Quotient.sound H0 sameDisk u v⟩

theorem forget_change (u : H0) (b : Chart) : forget (change u b) = forget u :=
  ((forget_eq _ _).mpr ⟨b,rfl⟩).symm

theorem forget_section (d : Disk) : forget (sectionField d) = d := Quotient.out_eq d

theorem forget_orbit (d : Disk) (b : Chart) : forget (change (sectionField d) b) = d := by
  rw [forget_change,forget_section]

variable (M : Measure Chart) [M.IsHaarMeasure]

theorem orbit_eq {f : H0 → ℝ≥0∞} (hf : Measurable f) (w : H0) :
    orbit M change f (sectionField (forget w)) = orbit M change f w := by
  obtain ⟨b,hb⟩ := (forget_eq w (sectionField (forget w))).mp (forget_section _).symm
  rw [← hb,orbit_invariant (haar_left M) measurable_change change_mul hf]

theorem measurable_disk_integral {f : H0 → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun d => orbit M change f (sectionField d)) := by
  apply measurable_from_quotient.mpr
  change Measurable (fun w : H0 => orbit M change f (sectionField (forget w)))
  simp_rw [orbit_eq M hf]
  exact measurable_orbit measurable_change hf

theorem disk_sigma (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    SigmaFinite (diskLaw B p q) :=
  TwoCharge.sigmaFinite_liouville (probes B.e B.ortho)
    (bulk_summable B.e B.ortho) harmonic_summable hp hq

theorem disk_unique (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {δ δ' : Measure Disk}
    (hu : Uniform (diskLaw B p q) M change δ sectionField)
    (hu' : Uniform (diskLaw B p q) M change δ' sectionField) : δ = δ' := by
  letI := disk_sigma B hp hq
  exact uniform_unique (haar_left M) measurable_change change_mul hu hu' forget
    measurable_forget forget_orbit (fun d => ⟨1,(change_one _).symm⟩)

/-- Theorem 1.5 (ii) implies (iii) on the disk dual, for an arbitrary
left Haar normalization and any two positive charges. -/
theorem embedding_to_mark (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hu : Embedded (diskLaw B p q) M change sectionField) :
    Marked (diskLaw B p q) change move := by
  letI := disk_sigma B hp hq
  obtain ⟨δ,_,hu⟩ := hu
  exact uniform_to_one_mark (haar_left M) measurable_change change_mul
    (fun c => c.invariant B hp hq) hu mark cont_mark.measurable move
    (fun c => (c.cont_move).measurable) move_mark

end Chart
end DiskDet.Sobolev

