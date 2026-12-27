import DiskDet.DiameterRectangle

/-! The two harmonic branches and the flux of the actual Cayley offset. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology
noncomputable section
namespace DiskDet.DiameterGreen
open CayleyKernel
set_option maxHeartbeats 600000

def branch (s : ℝ) (z : ℂ) := Real.log 2 - 2 * Real.log ‖(s : ℂ) + z‖

theorem branch_harmonic {s : ℝ} {z : ℂ} (hn : s + z.re ≠ 0) :
    HarmonicAt (branch s) z := by
  have hn' : (s : ℂ) + z ≠ 0 := fun e => hn (by simpa using congrArg re e)
  have h : AnalyticAt ℂ (fun w : ℂ => (s : ℂ) + w) z := analyticAt_const.add analyticAt_id
  have hc : HarmonicAt (fun _ : ℂ => Real.log 2) z :=
    (analyticAt_const (v := ((Real.log 2 : ℝ) : ℂ))).harmonicAt_re
  simpa only [branch, Pi.add_def, Pi.smul_def, smul_eq_mul, neg_mul, sub_eq_add_neg] using
    hc.add ((h.harmonicAt_log_norm hn').const_smul (c := -2))

theorem branches (z : ℂ) :
    (z.re ≤ 0 → offset z = branch (-1) z) ∧
    (0 ≤ z.re → offset z = branch 1 z) := by
  have h : ‖1 + z‖ ^ 2 - ‖1 - z‖ ^ 2 = 4 * z.re := by
    simp [Complex.sq_norm, normSq_apply]
    ring
  have e : ‖((-1:ℝ):ℂ) + z‖ = ‖1-z‖ := by
    rw [ofReal_neg, ofReal_one, neg_add_eq_sub, norm_sub_rev]
  constructor
  · intro hz
    rw [offset, branch, e, max_eq_left (by nlinarith [norm_nonneg (1-z)])]
  · intro hz
    rw [offset, branch, ofReal_one, max_eq_right (by nlinarith [norm_nonneg (1+z)])]

theorem branch_formula (s : ℝ) :
    branch s = fun z => Real.log 2 - Real.log ((s+z.re)^2 + z.im^2) := by
  funext z
  have he : ‖(s : ℂ) + z‖ ^ 2 = (s+z.re)^2 + z.im^2 := by
    rw [Complex.sq_norm]
    simp [normSq_apply, sq]
  rw [branch, ← he, Real.log_pow]
  norm_num

theorem normal (s y : ℝ) (hs : s^2 = 1) :
    d 1 (branch s) (plane (0,y)) = -2*s / (1+y^2) := by
  let z := plane (0,y)
  have H : (s + z.re)^2 + z.im^2 ≠ 0 := by
    change (s + 0)^2 + y^2 ≠ 0
    rw [add_zero, hs]
    positivity
  have hr := (reCLM.hasFDerivAt (x := z)).const_add s
  have hi := imCLM.hasFDerivAt (x := z)
  simp only [sq] at H
  have hd := (((hr.fun_mul hr).fun_add (hi.fun_mul hi)).log H).const_sub (Real.log 2)
  rw [d, branch_formula]
  simp only [sq]
  change fderiv ℝ _ z 1 = _
  rw [show (fun z : ℂ => Real.log 2 - Real.log ((s + z.re)*(s + z.re) + z.im*z.im)) =
    (fun z : ℂ => Real.log 2 - Real.log ((s + reCLM z)*(s + reCLM z) + imCLM z*imCLM z)) from rfl,
    hd.fderiv]
  simp [z, plane, hs, div_eq_mul_inv, ← sq]
  ring

theorem flux_jump (t : ℂ → ℝ) (y : ℝ) :
    flux (branch (-1)) t 1 (plane (0,y)) - flux (branch 1) t 1 (plane (0,y)) =
      4 / (1+y^2) * t (plane (0,y)) := by
  obtain ⟨h,k⟩ := branches (plane (0,y))
  rw [flux, flux, ← h le_rfl, ← k le_rfl, normal _ _ (by norm_num), normal _ _ (by norm_num)]
  ring

end DiskDet.DiameterGreen
