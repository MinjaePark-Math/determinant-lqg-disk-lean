import DiskDet.ConditionalRim
import DiskDet.MatchedBlocks

/-! # Reconstructing the target from the retained harmonic block -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace Forecast

open SequenceLaw RecoveredModes
open scoped ProbabilityTheory

open ThreePoint

abbrev Output := H0 × ProbabilityMeasure Boundary

variable {β : ℝ} (h : β ∈ Ioo (0:ℝ) 2) (L : ℝ≥0)

def marginal := (radialRecord h).toMeasure.map Prod.fst

instance : IsProbabilityMeasure (marginal h) :=
  Measure.isProbabilityMeasure_map measurable_fst.aemeasurable

def amend (m : ℕ) (v : Fin (2*m) → ℝ) (x : H0) : Output :=
  (x + predictC (marginal h) (constantRead h L) m v • oneImage,
    predictB (marginal h) (boundaryRead_meas h) m v)

theorem amend_meas (m : ℕ) : Measurable (Function.uncurry (amend h L m)) :=
  (measurable_snd.add (((predictC_meas _ (constantRead_meas h L) m).comp
    measurable_fst).smul measurable_const)).prodMk
    ((predictB_meas (marginal h) (boundaryRead_meas h) m).comp measurable_fst)

def ideal (B : SmoothBasis) (z : Sample) : Output :=
  (centeredSample B z + constantRead h L z.2.1 • oneImage,boundaryRead h z.2.1)

theorem ideal_meas (B : SmoothBasis) : Measurable (ideal h L B) :=
  ((measurable_centeredSample B).add (((constantRead_meas h L).comp
    (measurable_fst.comp measurable_snd)).smul measurable_const)).prodMk
    ((boundaryRead_meas h).comp (measurable_fst.comp measurable_snd))

def fromBlock (B : SmoothBasis) (i : ℕ × ℕ) : Block i.1 (2*i.2) → Output :=
  Function.uncurry (amend h L i.2) ∘ fun v : Block i.1 (2*i.2) => (v.2,evalBlock B v)

theorem fromBlock_meas (B : SmoothBasis) (i : ℕ × ℕ) : Measurable (fromBlock h L B i) :=
  (amend_meas h L i.2).comp
    ((measurable_snd : Measurable (Prod.snd : Block i.1 (2*i.2) → _)).prodMk
      (measurable_evalBlock (n := i.1) (k := 2*i.2) B))

theorem target_limit (B : SmoothBasis) {b : Charges} (hb : b.β ∈ Ioo (0:ℝ) 2)
    (hr : b.r = boundaryCharge b.β) :
    ∀ᵐ y ∂sampleLaw b.q (radialRecord hb).toMeasure,
      Tendsto (fun i : ℕ × ℕ => fromBlock hb L B i (head i.1 i.2 y)) atTop
        (𝓝 (ideal hb L B y)) := by
  have e := radial_admissible hb hr (Complex.isPrimitiveRoot_exp 3 (by decide))
  have hq : MeasurePreserving (fun y : Sample => y.2.1)
      (sampleLaw b.q (radialRecord hb).toMeasure) (marginal hb) := by
    refine ⟨measurable_fst.comp measurable_snd,?_⟩
    change Measure.map (Prod.fst ∘ Prod.snd) _ = _
    rw [← Measure.map_map measurable_fst measurable_snd,sampleLaw,Measure.map_snd_prod,
      measure_univ,one_smul]
    rfl
  filter_upwards [target_block B e,
    hq.quasiMeasurePreserving.ae (predictC_limit (marginal hb) (constantRead_meas hb L)),
    hq.quasiMeasurePreserving.ae (predictB_limit (marginal hb) (boundaryRead_meas hb))]
    with y hy hc hlen
  simp only [fromBlock,Function.comp_apply,Function.uncurry,amend,ideal]
  exact (hy.add ((hc.comp snd_top).smul_const oneImage)).prodMk_nhds (hlen.comp snd_top)

end Forecast

end DiskDet.Sobolev.Change

