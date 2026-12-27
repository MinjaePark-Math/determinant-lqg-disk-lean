import DiskDet.RadialIdentification
import DiskDet.RootPotential
import DiskDet.SemicircleEnsemble

/-! # Identifying the perimeter bias in the subcritical three-point chart

The exponential and real-power conventions for the cubic insertion assign
different values at the three marked points. The underlying circle chaos
is diffuse, so they give exactly the same raw measure and bias.
-/
open Filter MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Change Sobolev.Chart.Barrier
open TripleAction (sub_inserted sub_tilt markedMass sub_limit)
local notation "Pstd" => Loops.coordinateLaw 1
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000
variable {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2)

theorem inserted_eq :
    (fun x => Insert.rawLength a (Shift.circle ha x)) =ᵐ[Pstd] sub_inserted ha.1 ha.2 := by
  filter_upwards [circle_eq_sub_limit ha,TripleAction.sub_atomless ha.1 ha.2] with x hx hn
  rw [hx,Insert.rawLength,TripleAction.sub_inserted]
  apply withDensity_congr_ae
  filter_upwards [Insert.three_null (Complex.isPrimitiveRoot_exp 3 (by decide))
    (sub_limit ha.1 ha.2 x)] with z hz
  rw [Insert.jac,RadialMeasure.insertion_off_marks a z (sub_ne_zero.mp hz).symm]

theorem mass_eq :
    (fun x => (ThreePoint.mass ha x).toReal) =ᵐ[Pstd] markedMass ha.1 ha.2 := by
  filter_upwards [inserted_eq ha] with x hx
  exact congrArg (fun μ : Measure UniformEmbedding.Boundary => (μ univ).toReal) hx

theorem source_eq : ThreePoint.source ha = sub_tilt ha.1 ha.2 := by
  let f := fun x => ENNReal.ofReal (Insert.moment a (Shift.circle ha) x)
  let g := fun x => (((markedMass ha.1 ha.2 x).toNNReal ^ (4/a^2-2 : ℝ) : ℝ≥0) : ℝ≥0∞)
  have he : f =ᵐ[Pstd] g := by
    filter_upwards [mass_eq ha] with x hx
    change ENNReal.ofReal ((ThreePoint.mass ha x).toReal ^ (4/a^2-2 : ℝ)) = _
    rw [hx,ENNReal.ofReal,Real.toNNReal_rpow_of_nonneg
      (show 0 ≤ markedMass ha.1 ha.2 x from ENNReal.toReal_nonneg)]
  apply withDensity_congr_ae
  change DiskDet.Boundary.normalize Pstd f =ᵐ[Pstd] DiskDet.Boundary.normalize Pstd g
  unfold DiskDet.Boundary.normalize
  rw [lintegral_congr_ae he]
  filter_upwards [he] with x hx
  rw [hx]

/-- In the full GFF convention the deterministic scale appears in the
raw mass. The product splitting survives the perimeter tilt. -/
theorem tilted_product :
    tiltedSource ha = (Pstd).prod (sub_tilt ha.1 ha.2) := by
  rw [tiltedSource_product, source_eq]

end DiskDet.Semicircle
