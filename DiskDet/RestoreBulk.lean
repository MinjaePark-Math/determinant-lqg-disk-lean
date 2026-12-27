import DiskDet.PlanarCluster
import DiskDet.RetainedLength

/-! # Joint convergence after restoring the independent Gaussian bulk -/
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

open HarmonicMass Readout Forecast Retained
attribute [local instance] planeMeas planeBorel planeCountable

variable (B : SmoothBasis)

def restore (z : ℝ × H0 × Planar) : Output :=
  (z.1 • z.2.1 + observe z.2.2.1,z.2.2.2)

theorem restore_cont : Continuous restore := by
  unfold restore
  fun_prop

def observed (q : ℝ) (ρ : ProbabilityMeasure Record) : ProbabilityMeasure Output :=
  ⟨(sampleLaw q ρ.toMeasure).map (retain B),
    Measure.isProbabilityMeasure_map (retain_meas B).aemeasurable⟩

def prepare (c : ℝ) (ρ : ProbabilityMeasure Record) :=
  (diracProba c).prod ((gaussianLaw B.e).prod (planarLaw ρ))

theorem observed_eq {q : ℝ} (hq : 0 < q) (ρ : ProbabilityMeasure Record) :
    observed B q ρ = (prepare B (1/q) ρ).map restore_cont.measurable.aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  have he : source q = (source 1).map (scale (1/q)) :=
    (full_transport_law (by norm_num) hq).symm
  have hs : Measurable (scale (1/q)) := by unfold Readout.scale; fun_prop
  have hi := Measure.map_prod_map (source 1) ρ.toMeasure hs measurable_id
  rw [Measure.map_id] at hi
  have hg := Measure.map_prod_map (source 1) ρ.toMeasure
    (measurable_field id (bulk B.e)) coupled_meas
  have hmk : Measurable (Prod.mk (1/q) : H0 × Planar → ℝ × H0 × Planar) :=
    measurable_const.prodMk measurable_id
  change ((source q).prod ρ.toMeasure).map (retain B) = _
  rw [he,hi,Measure.map_map (retain_meas B) (hs.prodMap measurable_id),
    prepare,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    diracProba,ProbabilityMeasure.coe_mk,Measure.dirac_prod,
    Measure.map_map restore_cont.measurable hmk,ProbabilityMeasure.toMeasure_prod]
  change _ = (((source 1).map (field id (bulk B.e))).prod
    (ρ.toMeasure.map coupled)).map (restore ∘ Prod.mk (1/q))
  rw [hg,Measure.map_map (restore_cont.measurable.comp hmk)
    ((measurable_field id _).prodMap coupled_meas)]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (bulk_ae B (by norm_num : (0:ℝ) < 1))] with z hz
  change (field id (bulk B.e) (scale (1/q) z.1) + _,z.2.2) =
    ((1/q) • field id (bulk B.e) z.1 + _,z.2.2)
  rw [field_scale id (bulk B.e) z.1 hz (1/q)]
  rfl

variable {β : ℕ → ℝ} (h : ∀ n, β n ∈ Ioo (0:ℝ) 2)
    (hl : Tendsto β atTop (𝓝 2)) {ρ : ProbabilityMeasure Record}
    (hc : Tendsto (fun n => radialRecord (h n)) atTop (𝓝 ρ))

include hl hc in
theorem observed_limit {q : ℕ → ℝ} {p : ℝ} (hq : ∀ n, 0 < q n)
    (hp : 0 < p) (hlim : Tendsto q atTop (𝓝 p)) :
    Tendsto (fun n => observed B (q n) (radialRecord (h n))) atTop (𝓝 (observed B p ρ)) := by
  simp_rw [fun i => observed_eq B (hq i),observed_eq B hp]
  have hd : Tendsto (fun n => diracProba (1/q n)) atTop (𝓝 (diracProba (1/p))) :=
    (continuous_diracProba.tendsto _).comp (tendsto_const_nhds.div hlim hp.ne')
  have hg := (ProbabilityMeasure.continuous_prod.tendsto _).comp
    ((tendsto_const_nhds (x := gaussianLaw B.e)).prodMk_nhds (planar_limit h hl hc))
  have hu := (ProbabilityMeasure.continuous_prod.tendsto _).comp (hd.prodMk_nhds hg)
  exact (ProbabilityMeasure.continuous_map restore_cont).continuousAt.tendsto.comp hu

end NearCritical

end DiskDet.Sobolev.Change

