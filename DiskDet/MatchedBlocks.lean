import DiskDet.ThreePointWeight
import DiskDet.VaryingProjection

/-! # Coupling estimates for the biased radial fields -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

open ThreePoint SequenceLaw

theorem fst_top : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
  tendsto_atTop.mpr fun n => (eventually_ge_atTop (n,n)).mono fun _ h => h.1

theorem snd_top : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
  tendsto_atTop.mpr fun n => (eventually_ge_atTop (n,n)).mono fun _ h => h.2

variable (B : SmoothBasis) {a b : Charges} {ζ : ℂ} {P Q : Measure State}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {r t : ℝ}
  (d : Admissible P a ζ r) (e : Admissible Q b ζ t)

theorem match_blocks (i : ℕ × ℕ) :
    let U := tilted (diskData B d) (diskData B e) ζ i
    IsProbabilityMeasure U ∧ U.map (head i.1 i.2) = (sampleLaw b.q Q).map (head i.1 i.2) := by
  let D := diskData B d
  let T := diskData B e
  exact ((D.harmonic i).transfer (T.harmonic i) d.hζ a b (D.gaussian i) (T.gaussian i)
    (D.control i) (T.control i) (D.mBulk i) (T.mBulk i) (D.lawBulk i) (T.lawBulk i)
    (D.indep i) (T.indep i)).2.2.2

theorem source_error (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => tilted (diskData B d) (diskData B e) ζ i
      {x | ε ≤ dist (evalBlock B (head i.1 i.2 x)) (centeredSample B x)}) atTop (𝓝 0) := by
  let D := diskData B d
  let T := diskData B e
  let F := fun i z => ratioAt D T ζ i z /
    ∫⁻ ω, ratioAt D T ζ i (D.project i ω) ∂sampleLaw a.q P
  have hm (i) : Measurable (F i) :=
    (measurable_weight (N := i.1) ζ a b (D.harmonic i).measurable_correction
      (T.harmonic i).measurable_correction).ennreal_ofReal.div measurable_const
  have hu (i : ℕ × ℕ) := (measurable_evalBlock B (n := i.1) (k := 2*i.2)).comp (D.measurable i)
  exact remainder_limit (L := D.project) (V := fun i => evalBlock B ∘ D.project i)
    (F := F) snd_top D.rem D.measurable (measurable_centeredSample B) hu (diskData_loss B d) hm
    (fun i => (match_blocks B d e i).1) ε hε

include e in
theorem target_block :
    ∀ᵐ y ∂sampleLaw b.q Q,
      Tendsto (fun i : ℕ × ℕ => evalBlock B (head i.1 i.2 y)) atTop (𝓝 (centeredSample B y)) := by
  have ht : Tendsto (fun i : ℕ × ℕ => 2*i.2) atTop atTop :=
    tendsto_atTop_mono (fun i => by omega) snd_top
  unfold sampleLaw
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (bulk_ae B b.hq),
    Measure.quasiMeasurePreserving_snd.ae e.converges] with z hx hy
  simp_rw [evalBlock_head]
  exact (hx.comp fst_top).add (observe.continuous.continuousAt.tendsto.comp
    (hy.tendsto_sum_nat.comp ht))

end DiskDet.Sobolev.Change

