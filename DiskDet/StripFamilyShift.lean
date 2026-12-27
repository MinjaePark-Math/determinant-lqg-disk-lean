import DiskDet.StripGaussianFamily

/-! Cameron–Martin translation for an arbitrary family of first-chaos variables. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev Semicircle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
local notation "Ω" => FreeSample
local notation "Pstd" => Loops.coordinateLaw 1
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable {ι : Type*} {X : ι → Ω → ℝ} {Y : Ω → ℝ}

def changeNoise (Y : Ω → ℝ) (u : ℝ) :=
  freeSource.withDensity (HalfPlane.tilt u (variance Y freeSource) ∘ Y)

theorem noise_ac (Y : Ω → ℝ) (u : ℝ) : changeNoise Y u ≪ freeSource :=
  withDensity_absolutelyContinuous _ _

theorem family_shift (hm : ∀ i, Measurable (X i)) (hx : ∀ i, LinearNoise (X i))
    (hm' : Measurable Y) (hy : LinearNoise Y) (u : ℝ) :
    (changeNoise Y u).map (fun ω i => X i ω - u * covariance (X i) Y freeSource) =
      freeSource.map (fun ω i => X i ω) := by
  let M : ∀ J : Finset ι, Measure (J → ℝ) :=
    fun J => (freeSource.map (fun ω i => X i ω)).map (J.restrict (π := fun _ => ℝ))
  letI (J : Finset ι) : IsFiniteMeasure (M J) := by unfold M; infer_instance
  have h₁ : Measurable (fun ω i => X i ω - u * covariance (X i) Y freeSource) :=
    measurable_pi_lambda _ fun i => (hm i).sub measurable_const
  apply IsProjectiveLimit.unique (P := M) _ (fun _ => rfl)
  intro J
  have hj : Measurable (J.restrict (π := fun _ => ℝ)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  unfold M
  rw [Measure.map_map hj h₁,Measure.map_map hj (measurable_pi_lambda _ hm)]
  have he := HalfPlane.cancel_shift (family_pair (X := fun j : J => X j.val)
    (fun j => hx j.val) hy) (measurable_pi_lambda _ fun j => hm j.val) hm' u
  refine Eq.trans ?_ he
  apply Measure.map_congr
  refine ae_of_all _ fun ω => funext fun j => ?_
  change X j.val ω - u * covariance (X j.val) Y freeSource =
    X j.val ω + u * (-covariance (X j.val) Y freeSource)
  ring

end DiskDet.DiameterGreen
