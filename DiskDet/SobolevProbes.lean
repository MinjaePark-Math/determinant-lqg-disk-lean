import DiskDet.SobolevDisk
import DiskDet.HarmonicMass
import DiskDet.HarmonicMoments
import DiskDet.LiouvilleField

/-! # Continuous probes on the disk
The bulk probes use minus the mathematical Laplacian, as in the positive
Laplacian convention in the manuscript. The other probes are compact radial
moments applied after subtracting the recovered bulk. -/
open MeasureTheory Complex Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000
namespace DiskDet.Sobolev
open HarmonicMass HarmonicMoments
noncomputable section

instance measurable_H0 : MeasurableSpace H0 := borel H0
instance borel_H0 : BorelSpace H0 := ⟨rfl⟩

def dir (v : ℂ) (f : Test) : Test := by
  refine ⟨fun z => fderiv ℝ f.val z v, ?_, ?_⟩
  · exact ((smooth f).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  · apply Set.Subset.trans _ (inside f)
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra h
    exact hz (by simp [fderiv_of_notMem_tsupport ℝ h])

def negativeLap (f : Test) := -(dir 1 (dir 1 f) + dir I (dir I f))

private theorem smooth₂ (f : Test) : ContDiff ℝ 2 f.val :=
  (smooth f).of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))

theorem negativeLap_eq (f : Test) (z : ℂ) : (negativeLap f).val z = -(Δ f.val) z := by
  have hd := ((smooth₂ f).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have he (v : ℂ) : (dir v (dir v f)).val z = fderiv ℝ (fderiv ℝ f.val) z v v := by
    change fderiv ℝ (fun a => fderiv ℝ f.val a v) z v = _
    rw [fderiv_clm_apply (hd z) (differentiableAt_const (c := v))]
    simp
  change -((dir 1 (dir 1 f)).val z + (dir I (dir I f)).val z) = _
  simp [he, laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]

theorem plane_values (f : Test) : plane f.val (smooth f).continuous = values f := by
  apply Lp.ext
  filter_upwards [plane_ae f.val (smooth f).continuous, values_ae f] with z hz he
  rw [hz, he]
  by_cases h : z ∈ D
  · exact Set.indicator_of_mem h _
  · rw [Set.indicator_of_notMem h, image_eq_zero_of_notMem_tsupport (fun h' => h (inside f h'))]

def readTest (t : Test) : H0 →L[ℝ] ℝ := innerSL ℝ (into t)

theorem read_plane (t : Test) (f : ℂ → ℝ) (hf : Continuous f) :
    readTest t (observe (plane f hf)) = ∫ z in D, f z * t.val z := by
  change ⟪into t, observe (plane f hf)⟫_ℝ = _
  rw [real_inner_comm, pairing, ← plane_values, plane_inner]

def coefficient (t : Test) : H0 →L[ℝ] ℝ := (2 * Real.pi)⁻¹ • readTest (negativeLap t)

theorem coefficient_eval (t : Test) (f : ℂ → ℝ) (hf : Continuous f) :
    coefficient t (observe (plane f hf)) = (2*Real.pi)⁻¹ * ∫ z in D, f z * (-(Δ t.val) z) := by
  simp only [coefficient, ContinuousLinearMap.smul_apply, smul_eq_mul, read_plane, negativeLap_eq]

theorem coefficient_bulk (t f : Test) : coefficient t (observe (values f)) = ⟪into f,into t⟫_ℝ := by
  rw [← plane_values, coefficient_eval,
    DirichletEnergy.disk_mode_pairing (smooth₂ f)
      (smooth₂ t) (inside f), energy]

theorem coefficient_harmonic (t : Test) (f : ℂ → ℝ) (hf : Continuous f)
    (hh : HarmonicOnNhd f D) : coefficient t (observe (plane f hf)) = 0 := by
  rw [coefficient_eval, DirichletEnergy.disk_harmonic_laplacian_test hh
    (smooth₂ t) (inside t), mul_zero]

def bulk (e : ℕ → Test) (i : ℕ) := observe (values (e i))
def harmonicImage (j : ℕ) := observe (planeMode j)
def oneImage := observe (plane (fun _ => 1) continuous_const)
def moment (j : ℕ) : Test := ⟨harmonicTest j, harmonicTest_smooth j, harmonicTest_support j⟩
def average : Test := ⟨constantTest,constantTest_smooth,constantTest_support⟩

theorem harmonic_summable : Summable (fun j => ‖harmonicImage j‖ ^ 2) := summable_image observe

/-- Deterministic disk dualities for the same observations at all charges. -/
def probes (e : ℕ → Test) (he : Orthonormal ℝ (into ∘ e)) :
    TwoCharge.Probes (bulk e) harmonicImage oneImage where
  bulk i := coefficient (e i)
  harmonic i := readTest (moment i)
  constant := readTest average
  bulk_v i j := by
    rw [bulk, coefficient_bulk]
    simpa only [Function.comp_apply, eq_comm] using (orthonormal_iff_ite.mp he j i)
  bulk_w i j := coefficient_harmonic _ _ (continuous_mode j) (HarmonicMass.harmonic j D)
  bulk_c i := coefficient_harmonic _ _ continuous_const (fun _ _ =>
    ⟨contDiffAt_const, Filter.Eventually.of_forall (fun x => by
      simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply])⟩)
  harmonic_w i j := by
    rw [harmonicImage, planeMode, read_plane]
    simpa only [eq_comm] using harmonic_pairing j i
  harmonic_c i := by
    rw [oneImage, read_plane]
    simpa only [one_mul] using constant_harmonic_pairing i
  constant_w j := by
    rw [harmonicImage, planeMode, read_plane]
    exact harmonic_constant_pairing j
  constant_c := by
    rw [oneImage, read_plane]
    simpa only [one_mul] using constant_pairing

end
end DiskDet.Sobolev
