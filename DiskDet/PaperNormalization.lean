import DiskDet.StripInputB
import DiskDet.EndpointLimits

/-! Exact mass of the unnormalized weight in the semicircle convention. -/
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.DirichletHeat Sobolev.Change ThreePoint
open TripleAction.Palm.MarkLimit.Block
open ModeChange.TranslationTail
attribute [local instance] boundarySecondCountable boundaryBorel
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable (A : SmoothBasis) {a b p q : ℝ} (ha : a ∈ Ioc (0:ℝ) 2) (hb : b ∈ Ioc (0:ℝ) 2)

variable (hp : 0 < p) (hq : 0 < q)

theorem adjusted_normalization (L : ℝ≥0) (i : ℕ × ℕ) :
    (∫⁻ z, spectralWeight A ha hb hp hq i z ∂(qDisk A (adjustedFamily A ha) p a L).toMeasure) =
      (ENNReal.ofReal (ModeChange.factor (TripleAction.Palm.parameters hp ha.1) (TripleAction.Palm.parameters hq hb.1)
        i.1 (2*i.2)))⁻¹ := by
  have hm : Measurable (spectralWeight A ha hb hp hq i) := by
    rw [spectralWeight_eq]
    exact diskWeight_meas A ha hb hp hq i
  have hinv : spectralWeight A ha hb hp hq i ∘ translateField a = spectralWeight A ha hb hp hq i := by
    rw [spectralWeight_eq,TripleAction.Palm.MarkLimit.Block.diskWeight,Function.comp_assoc,
      show diskRead A ∘ translateField a = diskRead A from center_translate A a]
  rw [adjusted_disk,lintegral_map hm (translate_meas a)]
  change (∫⁻ z, (spectralWeight A ha hb hp hq i ∘ translateField a) z
    ∂(diskPairLaw A ha p L).toMeasure) = _
  rw [hinv]
  exact spectral_normalization A ha hb hp hq L i

end DiskDet.Semicircle
