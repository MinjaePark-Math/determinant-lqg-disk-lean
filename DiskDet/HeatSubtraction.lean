import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # The three singular powers in the Dirichlet heat expansion -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


def powerCut (a c : ℂ) (t : ℝ) : ℂ :=
  c * (Ioc 0 1).indicator (fun u : ℝ => (u : ℂ)^a) t

theorem power_local (a c : ℂ) : LocallyIntegrableOn (powerCut a c) (Ioi 0) := by
  have hc : ContinuousOn (fun t : ℝ => c * (t : ℂ)^a) (Ioi 0) := by
    intro t ht
    exact (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.cpow
      continuousAt_const (Complex.ofReal_mem_slitPlane.mpr ht))).continuousWithinAt
  have he : powerCut a c = (Ioc 0 1).indicator (fun t : ℝ => c * (t : ℂ)^a) := by
    ext t
    by_cases h : t ∈ Ioc (0 : ℝ) 1 <;> simp [powerCut,h]
  rw [he]
  intro x hx
  obtain ⟨U,hU,hi⟩ := hc.locallyIntegrableOn (μ := volume) measurableSet_Ioi x hx
  exact ⟨U,hU,hi.indicator measurableSet_Ioc⟩

theorem power_mellin {a s : ℂ} (c : ℂ) (hs : 0 < s.re + a.re) :
    HasMellin (powerCut a c) s (c / (s+a)) := by
  obtain ⟨hi,he⟩ := hasMellin_cpow_Ioc a hs
  have h := hasMellin_const_smul hi c
  rw [he,smul_eq_mul,← mul_div_assoc,mul_one] at h
  exact h

structure Coeff where
  area : ℝ
  rim : ℝ
  value : ℝ

def Coeff.model (P : Coeff) (t : ℝ) : ℂ :=
  powerCut (-1) P.area t + powerCut (-(1/2)) P.rim t + powerCut 0 P.value t

theorem Coeff.local_model (P : Coeff) : LocallyIntegrableOn P.model (Ioi 0) :=
  ((power_local (-1) P.area).add (power_local (-(1/2)) P.rim)).add (power_local 0 P.value)

theorem Coeff.model_mellin (P : Coeff) {s : ℂ} (hs : 1 < s.re) :
    HasMellin P.model s (P.area / (s-1) + P.rim / (s-1/2) + P.value / s) := by
  obtain ⟨ia,ea⟩ := power_mellin (s := s) (a := -1) P.area (by simp; linarith)
  obtain ⟨ib,eb⟩ := power_mellin (s := s) (a := -(1/2)) P.rim (by norm_num; linarith)
  obtain ⟨ic,ec⟩ := power_mellin (s := s) (a := 0) P.value (by simp; linarith)
  obtain ⟨iab,eab⟩ := hasMellin_add ia ib
  have h := hasMellin_add iab ic
  rw [eab,ea,eb,ec,add_zero,← sub_eq_add_neg,← sub_eq_add_neg] at h
  exact h

end DiskDet.Sobolev.Spectral

