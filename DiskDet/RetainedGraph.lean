import DiskDet.RetainedExceptional
import DiskDet.RetainedPush

/-! # Singularity of the limiting law and the target graph -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace Retained
open SequenceLaw Gaussian Translation


open Forecast

variable {s t : ℝ} (R : H0 → ProbabilityMeasure Boundary) (hR : Measurable R)

def graph := {p : Output | p.2 = R p.1}

include hR in
theorem graph_meas : MeasurableSet (graph R) :=
  (measurable_snd.prodMk (hR.comp measurable_fst)) isClosed_diagonal.measurableSet

def exceptional (s t τ : ℝ) : Set Output :=
  {p | (R p.1).toMeasure.IsOpenPosMeasure ∧ spin s τ p.2 = spin t τ (R p.1)}

include hR in
theorem exceptional_meas (s t τ : ℝ) : MeasurableSet (exceptional R s t τ) := by
  have h1 : Measurable (fun p : Output => spin s τ p.2) := (spin_cont s τ).measurable.comp (measurable_snd (α := H0))
  have h2 : Measurable (fun p : Output => spin t τ (R p.1)) := (spin_cont t τ).measurable.comp (hR.comp measurable_fst)
  exact (full_meas (ν := fun p : Output => (R p.1).toMeasure)
    (measurable_subtype_coe.comp (hR.comp measurable_fst))).inter
      ((h1.prodMk h2) isClosed_diagonal.measurableSet)

theorem exceptional_unique (hst : s ≠ t) (p : Output) :
    {τ | p ∈ exceptional R s t τ}.Subsingleton := by
  intro u hu v hv
  letI : (R p.1).toMeasure.IsOpenPosMeasure := hu.1
  exact spin_unique hst p.2 (R p.1) hu.2 hv.2

include hR in
theorem graph_singular {μ : Measure Output} [SFinite μ] {ν : Measure H0}
    (hst : s ≠ t) (hf : μ.map Prod.fst = ν)
    (hfull : ∀ᵐ w ∂ν, (R w).toMeasure.IsOpenPosMeasure)
    (hμ : ∀ τ, μ ≪ μ.map (turn s τ) + μ.map (turn s (-τ)))
    (hν : ∀ τ, (ν.map (fun x => (x,R x))).map (turn t τ) ≪ ν.map (fun x => (x,R x))) :
    μ.MutuallySingular (ν.map (fun x => (x,R x))) := by
  have hm : Measurable (fun x => (x,R x)) := measurable_id.prodMk hR
  have hG := graph_meas R hR
  have hQ : ∀ᵐ p ∂ν.map (fun x => (x,R x)), p ∈ graph R :=
    (ae_map_iff hm.aemeasurable hG).mpr (ae_of_all _ (fun _ => rfl))
  have hπ : MeasurePreserving (@Prod.fst H0 (ProbabilityMeasure Boundary)) μ ν :=
    ⟨measurable_fst,hf⟩
  have hnull (τ : ℝ) (he : μ (exceptional R s t τ) = 0) :
      μ.map (turn s τ) (graph R) = 0 := by
    have hq := (ae_map_iff (turn_cont t τ).measurable.aemeasurable hG).mp ((hν τ).ae_le hQ)
    have hx := (ae_map_iff hm.aemeasurable ((turn_cont t τ).measurable hG)).mp hq
    rw [Measure.map_apply (turn_cont s τ).measurable hG]
    apply measure_mono_null_ae _ he
    filter_upwards [hπ.quasiMeasurePreserving.ae hfull,hπ.quasiMeasurePreserving.ae hx] with p hp hu
    intro h
    change (turn s τ p).2 = R (turn s τ p).1 at h
    change (turn t τ (p.1,R p.1)).2 = R (turn t τ (p.1,R p.1)).1 at hu
    exact ⟨hp,h.trans hu.symm⟩
  obtain ⟨τ,h₁,h₂⟩ := two_null (μ := μ) (exceptional_meas R hR s t) (exceptional_unique R hst)
  refine ⟨graph R,hG,(hμ τ) ?_,ae_iff.mp hQ⟩
  rw [Measure.add_apply,hnull τ h₁,hnull (-τ) h₂,zero_add]

end Retained

end DiskDet.Sobolev.Change

