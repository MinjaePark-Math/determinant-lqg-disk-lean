import DiskDet.EndpointHarmonicReadout
import DiskDet.SpectralFamily

/-! # Restoring the zero mode and the length from all harmonic coefficients

The unnormalized length in Proposition 4.11 has total mass L exp(-s c).
Its normalization recovers the probability measure on the boundary, and
its total mass determines the missing constant at any positive perimeter.
-/
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Palm.MarkLimit.Block
open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open SequenceLaw TwoCharge UniformEmbedding HarmonicMass
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 140000

theorem family_put_average (a L : ℝ) (z : Chart) :
    localRead average (putLength L (coefficients a L,z)).1 =
      (1 / boundaryCharge a) * (localRead average z.1 + 2 / a * Real.log L) := by
  obtain ⟨A⟩ := has_smooth_basis
  have hc : readTest average oneImage = 1 := (Sobolev.probes A.e A.ortho).constant_c
  simp only [putLength,coefficients,map_smul,map_add,localRead_code,hc,smul_eq_mul,mul_one]

namespace HarmonicDecoder

theorem sum_center {a : ℝ} {x : Chart}
    (hx : soundAt (1/boundaryCharge a,x))
    (hs : HasSum (fun j => (recordAt a x).1 j • planeMode j)
      (Readout.field id planeMode (recordAt a x).1)) (L : ℝ) :
    localCode (sumRead (recordAt a x).1) =
      removeAverage (putLength L (coefficients a L,x)).1 := by
  obtain ⟨A⟩ := has_smooth_basis
  have hc : readTest average oneImage = 1 := (Sobolev.probes A.e A.ortho).constant_c
  change (1/boundaryCharge a) • removeAverage x.1 =
    localCode (harmonicSum (recordAt a x).1) at hx
  rw [harmonicSum,hs.tsum_eq] at hx
  rw [sumRead,← hx]
  simp only [removeAverage,putLength,coefficients,map_smul,map_add,localRead_code,hc,
    smul_eq_mul,mul_one,smul_add,smul_sub,smul_smul,add_smul]
  abel

def readConstant (s L : ℝ) (v : Perimeter) :=
  (Real.log L - Real.log (finite v).mass) / s

theorem readConstant_meas (s L : ℝ) : Measurable (readConstant s L) := by
  have hm : Continuous (fun v : Perimeter => ((finite v).mass : ℝ)) :=
    NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp
      (show Continuous finite from continuous_id))
  exact (measurable_const.sub hm.measurable.log).div_const _

theorem read_both {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (c : ℝ) (ν : ProbabilityMeasure BoundaryPoint) :
    let v := dilate (multiplier s (-c)) (dilate L.toNNReal ν.toFiniteMeasure)
    (finite v).normalize = ν ∧ readConstant s L v = c := by
  let k := multiplier s (-c) * L.toNNReal
  have hk : 0 < k := mul_pos (multiplier_pos s _) (Real.toNNReal_pos.mpr hL)
  have he : finite (dilate (multiplier s (-c)) (dilate L.toNNReal ν.toFiniteMeasure)) =
      k • ν.toFiniteMeasure := by
    simp only [finite,dilate,smul_smul,k]
  dsimp only
  rw [readConstant,he,scaled_mass]
  refine ⟨scaled_unit ν hk,?_⟩
  have hco : (k : ℝ) = Real.exp (s * (-c)) * L := by
    rw [show (k : ℝ) = Real.exp (s * (-c)) * (L.toNNReal : ℝ) from rfl,
      Real.coe_toNNReal L hL.le]
  rw [hco,Real.log_mul (Real.exp_pos _).ne' hL.ne',Real.log_exp]
  apply (div_eq_iff hs.ne').mpr
  ring

end HarmonicDecoder

open HarmonicDecoder

/-- Both readouts use only the harmonic coefficients, including at the
critical exponent. The boundary component is normalized to mass one. -/
theorem family_mode_readout (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)
    {L : ℝ} (hl : 0 < L) :
    ∃ (C : (ℕ → ℝ) → ℝ) (R : (ℕ → ℝ) → ProbabilityMeasure ModeChange.TranslationTail.Boundary),
      Measurable C ∧ Measurable R ∧ ∀ᵐ z ∂(unitFamily A ha).toMeasure,
        R (recordAt a z).1 = (recordAt a z).2 ∧
        C (recordAt a z).1 = localRead average (putLength L (coefficients a L,z)).1 := by
  obtain ⟨D,hD,hd⟩ := family_harmonic_readout A ha
  let v := D ∘ localCode ∘ sumRead
  let s := ModeChange.speed (boundaryCharge a) a
  have hs : 0 < s := by unfold s; rw [ModeChange.speed_eq ha.1]; positivity
  have hv : Measurable v := hD.comp (measurable_localCode.comp sumRead_meas)
  refine ⟨readConstant s L ∘ v,fun w => (finite (v w)).normalize,
    (readConstant_meas s L).comp hv,
    (measurable_normalize (show Continuous finite from continuous_id)).comp hv,?_⟩
  filter_upwards [hd,family_sound A ha,family_series A ha] with z hz hx hy
  have he : v (recordAt a z).1 =
      dilate (multiplier s (-(localRead average (putLength L (coefficients a L,z)).1)))
        (dilate L.toNNReal z.2.toFiniteMeasure) := by
    simp only [v,Function.comp_apply,sum_center hx hy L]
    exact hz L hl
  rw [Function.comp_apply,he]
  exact read_both hs hl _ z.2

end DiskDet.TripleAction.Palm.MarkLimit.Block
