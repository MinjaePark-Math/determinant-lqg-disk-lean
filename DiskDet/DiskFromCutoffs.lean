import DiskDet.DiskChange
import DiskDet.ModeCutoffLength
import DiskDet.TranslationPassage

/-! # Disk weighting from limits of boundary lengths

This separates two analytic inputs from the mode-change proof. In the
subcritical regime the raw boundary lengths must exist as exponential
cutoff limits with the required mass moment. At criticality one needs
weak convergence in the chart of the joint sequence of harmonic modes
and the normalized boundary measure. No translation formula is assumed. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
namespace DiskDet.Sobolev
noncomputable section
namespace Change
open ModeChange ModeChange.TranslationTail Subcritical.ModeCutoff
attribute [local instance] boundarySecondCountable boundaryBorel

def power (β : ℝ) := 4/β^2 - 2

/-- Here B_N is the deterministic reference measure at cutoff N.
K is the measurable limit before dividing by its total mass. -/
def SubcriticalLaw (β : ℝ) (P : ProbabilityMeasure Record) : Prop :=
  0 < β ∧ β < 2 ∧
  ∃ (ref : ℕ → Length) (K : Seq → Length) (hm : Measurable K),
    CriticalLength.InProbability (Subcritical.base (boundaryCharge β) β)
      (cutoff ref (speed (boundaryCharge β) β)) K ∧
    (∀ᵐ x ∂Subcritical.base (boundaryCharge β) β,
      (K x : Measure TranslationTail.Boundary) Set.univ ≠ 0) ∧
    Integrable (fun x => ((K x : Measure TranslationTail.Boundary) Set.univ).toReal ^ power β)
      (Subcritical.base (boundaryCharge β) β) ∧
    P.toMeasure = (Subcritical.KernelLength.data (kernel K hm)).law (boundaryCharge β) β (power β)

def ChartLaw (β : ℝ) (P : ProbabilityMeasure Record) : Prop :=
  SubcriticalLaw β P ∨ (β = 2 ∧
    ∃ (γ : ℕ → ℝ) (Q : ℕ → ProbabilityMeasure Record), Tendsto γ atTop (𝓝 2) ∧
      Tendsto Q atTop (𝓝 P) ∧ ∀ i, SubcriticalLaw (γ i) (Q i))

variable {P Q : ProbabilityMeasure Record} {β : ℝ} {ζ : ℂ} {a b : Charges}

theorem SubcriticalLaw.translation (h : SubcriticalLaw β P) (hζ : IsPrimitiveRoot ζ 3) :
    Formula P.toMeasure ζ (boundaryCharge β) (speed (boundaryCharge β) β) (power β) := by
  obtain ⟨hβ,_,ref,K,hm,h,hp,hi,hP⟩ := h
  rw [hP]
  exact (subcritical_translation (by linarith [charge_lower hβ]) hζ ref K hm h hp hi).2

theorem ChartLaw.translation (h : ChartLaw β P) (hζ : IsPrimitiveRoot ζ 3) :
    Formula P.toMeasure ζ (boundaryCharge β) (speed (boundaryCharge β) β) (power β) := by
  rcases h with h | ⟨rfl,γ,Q,hγ,hQ,h⟩
  · exact h.translation hζ
  · have he := critical_formula ζ hγ hQ fun i => (h i).translation hζ
    norm_num [boundaryCharge,speed,power]
    exact he

theorem ChartLaw.admissible (h : ChartLaw a.β P) (hr : a.r = boundaryCharge a.β)
    (hζ : IsPrimitiveRoot ζ 3) : Admissible P.toMeasure a ζ (power a.β) := by
  have hp : 0 < a.β := by
    rcases h with hh|hh
    · exact hh.1
    · rw [hh.1]; norm_num
  refine ⟨hζ,?_,?_⟩
  · have := a.hr
    unfold rate speed
    positivity
  · rw [rate,hr]
    exact h.translation hζ

/-- Theorem 1.8(ii) and Proposition 4.10 with the analytic input conditions
specified above for each chart. The projection law is an equality in
H⁻¹ × H⁻¹ and the weak limit is in H⁻¹. -/
theorem weighting_from_cutoffs (B : SmoothBasis) {det : (ℂ → ℝ) → ℝ}
    (hdet : PolyakovAlvarez det) (hζ : IsPrimitiveRoot ζ 3)
    (ha : a.r = boundaryCharge a.β) (hb : b.r = boundaryCharge b.β)
    (hP : ChartLaw a.β P) (hQ : ChartLaw b.β Q) :
    let R := reweighted B det ζ a b P.toMeasure Q.toMeasure (power a.β) (power b.β)
    (∀ i, IsProbabilityMeasure (R i) ∧
      (R i).map (cutoffPair B i) = (centeredDisk B b Q.toMeasure).toMeasure.map (cutoffPair B i)) ∧
    ∃ laws : ℕ × ℕ → ProbabilityMeasure H0,
      (∀ i, (laws i).toMeasure = R i) ∧
      Tendsto laws atTop (𝓝 (centeredDisk B b Q.toMeasure)) :=
  change_disk B hdet (hP.admissible ha hζ) (hQ.admissible hb hζ)

end Change

end
end DiskDet.Sobolev
