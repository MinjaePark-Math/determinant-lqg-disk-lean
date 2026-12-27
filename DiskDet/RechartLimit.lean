import DiskDet.WeylJoint
import DiskDet.SupercriticalMarks

/-! # Sampling the three-point chart along a weak limit

Only the limiting length needs to be diffuse. The field and the three
random points are transported together, including the varying charge.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction
open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

namespace Rechart

def lengthOf (z : Chart) : Perimeter := asPerimeter z.2

theorem length_cont : Continuous lengthOf :=
  ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_snd

theorem length_ne (z : Chart) : finite (lengthOf z) ≠ 0 := z.2.toFiniteMeasure_nonzero

def params (a : ℝ) := (boundaryCharge a,1 / boundaryCharge a)

def applyChart (t : Triple) (z : (ℝ × ℝ) × Chart × Triple) : Chart :=
  (z.1.1 • weyl t (z.1.2 • z.2.1.1,z.2.2),chartBoundary t (z.2.2,lengthOf z.2.1))

theorem continuous_apply (t : Triple) : Continuous (applyChart t) := by
  refine Continuous.prodMk (continuous_fst.fst.smul ((joint_weyl t).comp
    ((continuous_fst.snd.smul continuous_snd.fst.fst).prodMk continuous_snd.snd))) ?_
  apply continuous_iff_continuousAt.mpr
  intro z
  have hv : Continuous (fun w : (ℝ × ℝ) × Chart × Triple =>
      finite (push w.2.2 t (lengthOf w.2.1))) :=
    push_cont continuous_snd.snd continuous_const (length_cont.comp continuous_snd.fst)
  apply FiniteMeasure.tendsto_normalize_of_tendsto (hv.tendsto z)
  rw [← FiniteMeasure.mass_nonzero_iff,push_mass]
  exact ((FiniteMeasure.mass_nonzero_iff _).mpr (length_ne z.2.1))

theorem law (t : Triple) (a : ℝ) (ρ : ProbabilityMeasure Chart) :
    representative t (weyl_meas t) a ρ =
      ((diracProba (params a)).prod (orderedRecords t length_cont length_ne ρ)).map
        (continuous_apply t).measurable.aemeasurable := by
  apply Subtype.ext
  rw [ProbabilityMeasure.val_eq_to_measure,ProbabilityMeasure.val_eq_to_measure]
  apply Measure.ext_of_lintegral
  intro F hF
  rw [representative,ProbabilityMeasure.toMeasure_map,lintegral_map hF
    (unitImage_meas t (weyl_meas t) a),ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod,diracProba,ProbabilityMeasure.coe_mk,Measure.dirac_prod,
    Measure.map_map (continuous_apply t).measurable measurable_prodMk_left,
    lintegral_map hF ((continuous_apply t).measurable.comp measurable_prodMk_left)]
  refine Eq.trans ?_ (ordered_test t ρ length_cont length_ne
    (hF.comp ((continuous_apply t).measurable.comp (show Measurable (Prod.mk (params a) : Chart × Triple → _) from measurable_prodMk_left)))).symm
  exact Measure.lintegral_compProd (μ := ρ.toMeasure) (κ := unitDraws)
    (hF.comp (unitImage_meas t (weyl_meas t) a))

end Rechart

open Rechart Palm Palm.MarkLimit.Block

theorem representative_limit (t : Triple) {a : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure Chart}
    {ρ : ProbabilityMeasure Chart} (ht : Tendsto a atTop (𝓝 2)) (hm : Tendsto μ atTop (𝓝 ρ))
    (hd : ∀ᵐ z ∂ρ.toMeasure, NoAtoms z.2.toMeasure) :
    Tendsto (fun n => representative t (weyl_meas t) (a n) (μ n)) atTop
      (𝓝 (representative t (weyl_meas t) 2 ρ)) := by
  have hq : Tendsto (fun i => boundaryCharge (a i)) atTop (𝓝 (boundaryCharge 2)) :=
    (tendsto_const_nhds.div ht (by norm_num)).add (ht.div_const 2)
  have hp : Tendsto (fun i => params (a i)) atTop (𝓝 (params 2)) :=
    hq.prodMk_nhds (tendsto_const_nhds.div hq (by norm_num [boundaryCharge]))
  have hr := tendsto_ordered hm t length_cont length_ne hd
  simp_rw [Rechart.law]
  apply ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ _ (continuous_apply t)
  exact (ProbabilityMeasure.continuous_prod.tendsto _).comp
    (((continuous_diracProba.tendsto _).comp hp).prodMk_nhds hr)

/-- Subcritical chart identities identify the critical representative
without a separate critical embedding identity. -/
theorem critical_representative (A : SmoothBasis) {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hs : ∀ n, a n < 2) (ht : Tendsto a atTop (𝓝 2))
    {μ : ℕ → ProbabilityMeasure Chart} {ρ : ProbabilityMeasure Chart}
    (hm : Tendsto μ atTop (𝓝 ρ)) (hd : ∀ᵐ z ∂ρ.toMeasure, NoAtoms z.2.toMeasure)
    (he : ∀ n, representative target (weyl_meas target) (a n) (μ n) =
      combined A localCode (centered (a n) (criticalScale (a n)) (radialChart (ha n) (hs n)))) :
    representative target (weyl_meas target) 2 ρ = combined A localCode (criticalChart A) := by
  have hu := representative_limit target ht hm hd
  simp_rw [he] at hu
  exact tendsto_nhds_unique hu (combined_passage A ha hs ht A)

end DiskDet.TripleAction
