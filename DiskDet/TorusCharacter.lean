import DiskDet.FourierIBP
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # The centered unit square and the two-dimensional unit torus

The map reducing each coordinate modulo one transports planar Lebesgue
measure on the half-open unit square to normalized Haar measure. Its
measurable inverse chooses representatives in (-1/2, 1/2]. Pullback by
this map after rescaling the plane by one half turns the Fourier characters
into exactly the oscillatory factors used in the derivative estimates.
-/

open MeasureTheory Set UnitAddTorus
noncomputable section
namespace DiskDet.TorusCharacter

attribute [local instance] Real.fact_zero_lt_one

private theorem unit_preserving :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Ioc (-(1 / 2 : ℝ)) (1 / 2))) AddCircle.haarAddCircle := by
  have h := AddCircle.measurePreserving_mk 1 (-(1 / 2))
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul,
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
  exact h

-- Use the same normalized Haar measure instance as AddCircleMulti.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The centered half-open unit square. -/
def S : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ => Ioc (-(1 / 2 : ℝ)) (1 / 2))

theorem measurableSet_S : MeasurableSet S :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

/-- Coordinatewise reduction modulo one. -/
def wrap (p : Fin 2 → ℝ) : UnitAddTorus (Fin 2) := fun j => (p j : UnitAddCircle)

/-- The coordinatewise representative in the centered half-open square. -/
def unwrap (q : UnitAddTorus (Fin 2)) : Fin 2 → ℝ :=
  fun j => (AddCircle.measurableEquivIoc 1 (-(1 / 2)) (q j) : ℝ)

theorem measurable_unwrap : Measurable unwrap :=
  measurable_pi_iff.mpr fun j => measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIoc 1 (-(1 / 2))).measurable.comp (measurable_pi_apply j))

theorem unwrap_mem (q : UnitAddTorus (Fin 2)) : unwrap q ∈ S := by
  intro j _
  have h := (AddCircle.measurableEquivIoc 1 (-(1 / 2)) (q j)).property
  change unwrap q j ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2) + 1) at h
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
  exact h

theorem unwrap_wrap {p : Fin 2 → ℝ} (hp : p ∈ S) : unwrap (wrap p) = p := by
  funext j
  have h : p j ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2) + 1) := by
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    exact hp j (mem_univ j)
  exact congrArg Subtype.val ((AddCircle.measurableEquivIoc 1 (-(1 / 2))).apply_symm_apply
    ⟨p j, h⟩)

theorem wrap_unwrap (q : UnitAddTorus (Fin 2)) : wrap (unwrap q) = q := by
  funext j
  exact (AddCircle.measurableEquivIoc 1 (-(1 / 2))).symm_apply_apply (q j)

theorem measurePreserving_wrap : MeasurePreserving wrap (volume.restrict S) volume := by
  rw [S, volume_pi, Measure.restrict_pi_pi]
  exact measurePreserving_pi (fun _ : Fin 2 => volume.restrict (Ioc (-(1 / 2 : ℝ)) (1 / 2)))
    (fun _ => (volume : Measure UnitAddCircle)) (f := fun _ => ((↑) : ℝ → UnitAddCircle))
    (fun _ => unit_preserving)

/-- The sign and scale used in the plane Fourier estimates agree with
mathlib's coefficient convention on the unit torus. -/
theorem mFourier_char (n : Fin 2 → ℤ) (z : ℂ) :
    mFourier (-n) (wrap (Complex.measurableEquivPi ((2 : ℝ)⁻¹ • z))) =
      FourierIBP.char n z := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Pi.neg_apply, wrap,
    fourier_coe_apply, Complex.measurableEquivPi_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_one, Int.cast_neg,
    ← Complex.exp_add, FourierIBP.char]
  congr 1
  ring

theorem measurePreserving_unwrap :
    MeasurePreserving unwrap volume (volume.restrict S) := by
  refine ⟨measurable_unwrap, ?_⟩
  rw [← measurePreserving_wrap.map_eq, Measure.map_map measurable_unwrap
    measurePreserving_wrap.measurable]
  have he : unwrap ∘ wrap =ᵐ[volume.restrict S] id := by
    filter_upwards [ae_restrict_mem measurableSet_S] with p hp
    exact unwrap_wrap hp
  rw [Measure.map_congr he, Measure.map_id]

end DiskDet.TorusCharacter
