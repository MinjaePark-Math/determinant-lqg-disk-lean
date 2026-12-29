import DiskDet.DiskFields
import DiskDet.HarmonicEnergy

/-! # The disk anomaly at the bulk cutoff

The relative determinant is an arbitrary positive functional satisfying
the identity in Input A on smooth tests of zero total normal derivative.
The energy expression below supplies a concrete functional satisfying
this condition. Spectral identification of a zeta determinant requires
Input A itself. -/
open MeasureTheory Complex Metric InnerProductSpace
open scoped InnerProductSpace ContDiff
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
namespace DiskDet.Sobolev
noncomputable section

def dirichlet (f : ℂ → ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ z in D,
    fderiv ℝ f z 1 * fderiv ℝ f z 1 + fderiv ℝ f z I * fderiv ℝ f z I

def boundaryMean (f : ℂ → ℝ) := Real.circleAverage f 0 1

def fluxMean (f : ℂ → ℝ) := Real.circleAverage (fun z => fderiv ℝ f z z) 0 1

def energyDet (f : ℂ → ℝ) : ℝ := Real.exp (-dirichlet f / 6 - boundaryMean f / 3)

/-- Input A. On the unit circle the outward unit normal is z. The two
circle averages use arclength divided by 2π. -/
def PolyakovAlvarez (det : (ℂ → ℝ) → ℝ) : Prop :=
  ∀ f, ContDiff ℝ ∞ f → fluxMean f = 0 →
    0 < det f ∧ Real.log (det f) =
      -(∫ z in D, fderiv ℝ f z 1 * fderiv ℝ f z 1 + fderiv ℝ f z I * fderiv ℝ f z I) /
        (12 * Real.pi) - boundaryMean f / 3

theorem energyDet_formula : PolyakovAlvarez energyDet := by
  intro f _ _
  refine ⟨Real.exp_pos _, ?_⟩
  rw [energyDet,Real.log_exp,dirichlet]
  field_simp [Real.pi_ne_zero]
  ring

theorem PolyakovAlvarez.apply {det : (ℂ → ℝ) → ℝ} (h : PolyakovAlvarez det)
    (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (hflux : fluxMean f = 0) :
    det f = energyDet f := by
  obtain ⟨hp,hl⟩ := h f hf hflux
  obtain ⟨hp',hl'⟩ := energyDet_formula f hf hflux
  exact Real.log_injOn_pos hp hp' (hl.trans hl'.symm)

private theorem off_test (t : Test) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) |(1:ℝ)|) :
    z ∉ tsupport t.val := by
  have h : dist z (0:ℂ) = 1 := by simpa only [mem_sphere,abs_one] using hz
  intro hs
  exact (mem_ball.mp (inside t hs)).ne h

theorem boundary_test (t : Test) : boundaryMean t.val = 0 :=
  Real.circleAverage_const_on_circle (fun _ hz => image_eq_zero_of_notMem_tsupport (off_test t hz))

theorem flux_test (t : Test) : fluxMean t.val = 0 := by
  apply Real.circleAverage_const_on_circle
  intro z hz
  rw [fderiv_of_notMem_tsupport ℝ (off_test t hz)]
  rfl

def interiorCut (B : SmoothBasis) (n : ℕ) (x : ℕ → ℝ) : Test :=
  ∑ i : Fin n, x i.val • B.e i.val

theorem bulk_energy (B : SmoothBasis) (n : ℕ) (x : ℕ → ℝ) :
    dirichlet (interiorCut B n x).val = Gaussian.energy (SequenceLaw.firstModes n x) := by
  have h := B.ortho.comp Fin.val (Fin.val_injective (n := n))
  unfold dirichlet
  rw [← energy,interiorCut,map_sum]
  simp only [map_smul]
  have h' := h.inner_sum (SequenceLaw.firstModes n x) (SequenceLaw.firstModes n x) Finset.univ
  simpa only [Gaussian.energy,SequenceLaw.firstModes,Function.comp_apply,sq] using h'

theorem PolyakovAlvarez.bulk {det : (ℂ → ℝ) → ℝ} (h : PolyakovAlvarez det)
    (B : SmoothBasis) (n : ℕ) (x : ℕ → ℝ) :
    det (interiorCut B n x).val = Gaussian.anomaly (SequenceLaw.firstModes n x) := by
  rw [h.apply _ (smooth _) (flux_test _),energyDet,boundary_test,bulk_energy,zero_div,sub_zero]
  rfl

def boundaryCut (k : ℕ) (x : ℕ → ℝ) (u : ℝ) : ℂ → ℝ :=
  HarmonicEnergy.polynomial (Finset.range k) x + fun _ => u

theorem poly_smooth (s : Finset ℕ) (x : ℕ → ℝ) :
    ContDiff ℝ ∞ (HarmonicEnergy.polynomial s x) := by
  unfold HarmonicEnergy.polynomial
  exact ContDiff.sum (fun i _ => contDiff_const.mul (HarmonicMoments.harmonic_smooth i))

theorem boundaryCut_smooth (k : ℕ) (x : ℕ → ℝ) (u : ℝ) : ContDiff ℝ ∞ (boundaryCut k x u) :=
  (poly_smooth _ _).add contDiff_const

theorem boundaryCut_mean (k : ℕ) (x : ℕ → ℝ) (u : ℝ) :
    boundaryMean (boundaryCut k x u) = u := by
  rw [boundaryMean,boundaryCut,Real.circleAverage_add
    ((poly_smooth (Finset.range k) x).continuous.continuousOn.circleIntegrable') (circleIntegrable_const _ _ _),
    HarmonicEnergy.polynomial_average, Real.circleAverage_const, zero_add]

theorem boundaryCut_deriv (k : ℕ) (x : ℕ → ℝ) (u : ℝ) (z : ℂ) :
    fderiv ℝ (boundaryCut k x u) z = fderiv ℝ (HarmonicEnergy.polynomial (Finset.range k) x) z := by
  exact fderiv_add_const u

theorem boundaryCut_flux (k : ℕ) (x : ℕ → ℝ) (u : ℝ) :
    fluxMean (boundaryCut k x u) = 0 := by
  simp only [fluxMean,boundaryCut_deriv,HarmonicEnergy.polynomial_radial_average]

theorem boundaryCut_energy (k : ℕ) (x : ℕ → ℝ) (u : ℝ) :
    dirichlet (boundaryCut k x u) = Gaussian.energy (SequenceLaw.firstModes k x) := by
  simp only [dirichlet,boundaryCut_deriv,HarmonicEnergy.polynomial_pairing,
    Gaussian.energy, SequenceLaw.firstModes, sq]
  exact (Fin.sum_univ_eq_sum_range (fun j => x j * x j) k).symm

theorem PolyakovAlvarez.harmonic {det : (ℂ → ℝ) → ℝ} (h : PolyakovAlvarez det)
    (k : ℕ) (x : ℕ → ℝ) (u : ℝ) :
    det (boundaryCut k x u) = TwoCharge.harmonicDet (SequenceLaw.firstModes k x) u := by
  rw [h.apply _ (boundaryCut_smooth _ _ _) (boundaryCut_flux _ _ _),energyDet,
    boundaryCut_mean,boundaryCut_energy]
  rfl

open scoped ENNReal

/-- Equation (1.8) evaluated on a single Sobolev field. -/
def diskWeight (B : SmoothBasis) (det : (ℂ → ℝ) → ℝ)
    (p q b d : ℝ) (n m : ℕ) (W : H0) : ℝ≥0∞ :=
  let z := coordinates B W
  ENNReal.ofReal ((q/p)^n * (d/b)^(2*m) *
    det (interiorCut B n z.1.1).val ^ (3*(q^2-p^2)) *
    det (boundaryCut (2*m) z.1.2 z.2) ^ (3*(d^2-b^2)))

theorem diskWeight_eq (B : SmoothBasis) {det : (ℂ → ℝ) → ℝ} (h : PolyakovAlvarez det)
    (p q b d : ℝ) (n m : ℕ) :
    diskWeight B det p q b d n m = TwoCharge.tilt n m p q b d ∘ coordinates B := by
  funext W
  simp only [diskWeight,h.bulk,h.harmonic,TwoCharge.tilt,Function.comp_apply]

/-- Theorem 1.4 for the unit disk, assuming precisely the smooth anomaly
formula on the determinant side. Both cutoffs diverge in the product order. -/
theorem disk_weighting (B : SmoothBasis) {det : (ℂ → ℝ) → ℝ} (h : PolyakovAlvarez det)
    {p q b d : ℝ} (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (hd : 0 < d) :
    Conclusions B q d
      (fun n m => (diskLaw B p b).withDensity (diskWeight B det p q b d n m))
      (fun n m => cutoffCentered B n m p q b d) := by
  simp only [diskWeight_eq B h]
  exact evaluated_weighting B hp hq hb hd

/-- The energy form of the disk theorem, without any spectral input. -/
theorem disk_weighting_energy (B : SmoothBasis) {p q b d : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hb : 0 < b) (hd : 0 < d) :
    Conclusions B q d
      (fun n m => (diskLaw B p b).withDensity (diskWeight B energyDet p q b d n m))
      (fun n m => cutoffCentered B n m p q b d) :=
  disk_weighting B energyDet_formula hp hq hb hd

end
end DiskDet.Sobolev
