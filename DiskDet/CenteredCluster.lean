import DiskDet.RestoreBulk
import DiskDet.RetainedRadial
import DiskDet.JointCluster

/-! # Joint subsequences of the centered disks approaching the critical point -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace NearCritical
open SequenceLaw Gaussian Translation


open Forecast Retained ThreePoint
attribute [local instance] planeMeas planeBorel planeCountable

def centered (B : SmoothBasis) (L : ℝ≥0) {β : ℝ} (h : β ∈ Ioo (0:ℝ) 2) (q : ℝ) : Ensemble :=
  (qDisk B (ensemble h) q β L).map (observePair_meas B).aemeasurable

theorem centered_eq (B : SmoothBasis) (L : ℝ≥0) {β q : ℝ} (h : β ∈ Ioo (0:ℝ) 2)
    (hq : 0 < q) :
    centered B L h q = resize L (observed B q (radialRecord h)) := by
  let a : Charges := ⟨q,boundaryCharge β,β,hq,radial_charge_pos h⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [centered,ProbabilityMeasure.toMeasure_map,original_target B L (b := a) h,Retained.target_eq B (b := a) h]
  rfl

variable {β : ℕ → ℝ} (h : ∀ n, β n ∈ Ioo (0:ℝ) 2) (hl : Tendsto β atTop (𝓝 2))
    {ρ : ProbabilityMeasure Record} (hc : Tendsto (fun n => radialRecord (h n)) atTop (𝓝 ρ))

include hl hc in
theorem disk_limit (B : SmoothBasis) (L : ℝ≥0) {q : ℕ → ℝ} {p : ℝ} (hq : ∀ n, 0 < q n)
    (hp : 0 < p) (hlim : Tendsto q atTop (𝓝 p)) :
    Tendsto (fun n => centered B L (h n) (q n)) atTop (𝓝 (resize L (observed B p ρ))) := by
  simp_rw [fun n => centered_eq B L (h n) (hq n)]
  exact resize_limit L (observed_limit B h hl hc hq hp hlim)

include hl in
/-- No charge, basis, perimeter or target goes into the selection of the
subsequence. This is a statement about centered radial disks. -/
theorem centered_subsequence :
    ∃ (ρ : ProbabilityMeasure Record) (s : ℕ → ℕ), StrictMono s ∧
      Tendsto (fun n => radialRecord (h (s n))) atTop (𝓝 ρ) ∧
      Tendsto (fun n => planarLaw (radialRecord (h (s n)))) atTop (𝓝 (planarLaw ρ)) ∧
      (∀ (B : SmoothBasis) (L : ℝ≥0),
        Tendsto (fun n => centered B L (h (s n)) (boundaryCharge (β (s n))))
          atTop (𝓝 (resize L (observed B 2 ρ)))) ∧
      ∀ (B : SmoothBasis) (a b : Charges) (ζ : ℂ),
        IsPrimitiveRoot ζ 3 → a.β = 2 → a.r = 2 → b.r = boundaryCharge b.β →
        ∀ hb : b.β ∈ Ioo (0:ℝ) 2,
          Recorded B energyDet ζ a b ρ.toMeasure (-1) hb ∧
          ∀ L : ℝ≥0, 0 < L → Reconstructed B L energyDet ζ a b ρ.toMeasure (-1) hb := by
  obtain ⟨ρ,s,hs,hc,hr⟩ := joint_cluster h hl
  have ht := hl.comp hs.tendsto_atTop
  refine ⟨ρ,s,hs,hc,planar_limit (fun i => h (s i)) ht hc,fun B L => ?_,hr⟩
  have hb : ContinuousAt boundaryCharge 2 := by unfold boundaryCharge; fun_prop (disch := norm_num)
  have hlim : Tendsto (fun n => boundaryCharge (β (s n))) atTop (𝓝 2) := by
    have ht' := hb.tendsto.comp ht
    rw [show boundaryCharge 2 = 2 by norm_num [boundaryCharge]] at ht'
    exact ht'
  exact disk_limit (fun i => h (s i)) ht hc B L (fun i => radial_charge_pos (h (s i)))
    (by norm_num) hlim

end NearCritical

end DiskDet.Sobolev.Change

