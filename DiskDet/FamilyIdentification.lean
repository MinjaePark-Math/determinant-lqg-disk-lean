import DiskDet.SpectralFamily

/-! # Comparison with the disk family, including the critical endpoint

The comparison hypothesis concerns the unmarked embedding at a single
bulk charge. For a sequence of such disks, convergence in the three-point
chart follows from the constructed radial limit. No hypothesis on the
critical law of the candidate disks is needed for this convergence.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Palm.MarkLimit.Block
open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 140000

section Single
variable (A : SmoothBasis) {β C p : ℝ} (ha : β ∈ Ioc (0:ℝ) 2) (hp : 0 < p) (hc : 0 < C)
    {ρ : ProbabilityMeasure Chart} (hh : ∀ᵐ z ∂ρ.toMeasure, LocalHarmonic z.1)
    (hd : ∀ᵐ z ∂ρ.toMeasure, NoAtoms z.2.toMeasure)
    (he : OneCharge target A p β C ρ (lengthFamily A ha))

include hp hc hh hd he

/-- Both the constant and the law after drawing the marks are determined.
In particular, this comparison also applies at β = 2. -/
theorem identify_family_chart :
    C = constantFamily A ha ∧ representative target (weyl_meas target) β ρ = unitFamily A ha :=
  identify_candidate_chart target A ha.1 hp hc (family_positive A ha) hh hd
    (family_harmonic A ha) (lengthFamily_meas A ha) he (family_law A ha).1

/-- Selecting the chart at any positive perimeter gives the corresponding
harmonic field and boundary law of the same family. -/
theorem identify_family_at_length {L : ℝ} (hl : 0 < L) :
    selected target (weyl_meas target) (disksAt β ρ) L = atLength β L (unitFamily A ha) := by
  rw [selected_all target (weyl_meas target) (weyl_constants target) ha.1 ρ L hl,
    (identify_family_chart A ha hp hc hh hd he).2]

/-- Restore an independent Dirichlet field of any positive bulk charge.
The resulting local law is the image of the global pair used for weighting. -/
theorem identify_family_pair (q : ℝ) {L : ℝ} (hl : 0 < L) :
    (qDisk A (globalFamily A ha) q β L.toNNReal).toMeasure.map localPair =
      fullAt A q β L (representative target (weyl_meas target) β ρ) := by
  rw [(identify_family_chart A ha hp hc hh hd he).2]
  exact family_local A ha q hl
end Single

section Limit
variable (A : SmoothBasis) {β C p : ℕ → ℝ} (ha : ∀ i, 0 < β i) (hb : ∀ i, β i < 2)
    (ht : Tendsto β atTop (𝓝 2)) (hp : ∀ i, 0 < p i) (hc : ∀ i, 0 < C i)
    {ρ : ℕ → ProbabilityMeasure Chart}
    (hh : ∀ i, ∀ᵐ z ∂(ρ i).toMeasure, LocalHarmonic z.1)
    (hd : ∀ i, ∀ᵐ z ∂(ρ i).toMeasure, NoAtoms z.2.toMeasure)
    (he : ∀ i, OneCharge target A (p i) (β i) (C i) (ρ i) (radialJ (ha i) (hb i)))

include ha hb ht hp hc hh hd he

/-- Near-critical convergence of the observed field and measure, recovery
of the independent bulk at the endpoint, and convergence of the split laws. -/
theorem candidate_critical_passage :
    Tendsto (fun i => combined A localCode (centered (β i) (criticalScale (β i))
      (representative target (weyl_meas target) (β i) (ρ i)))) atTop
      (𝓝 (combined A localCode (criticalChart A))) ∧
    (combined A localCode (criticalChart A)).toMeasure.map (split A localCode localCoefficient) =
      (gaussianLaw A.e).toMeasure.prod (criticalChart A).toMeasure ∧
    Tendsto (fun i => (gaussianLaw A.e).prod (centered (β i) (criticalScale (β i))
      (representative target (weyl_meas target) (β i) (ρ i)))) atTop
      (𝓝 ((gaussianLaw A.e).prod (criticalChart A))) := by
  have hμ : Tendsto (fun i => combined A localCode (centered (β i) (criticalScale (β i))
      (representative target (weyl_meas target) (β i) (ρ i)))) atTop
      (𝓝 (combined A localCode (criticalChart A))) := by
    have h (i : ℕ) := (identify_subcritical_chart A (ha i) (hb i) (hp i) (hc i)
      (hh i) (hd i) (he i)).2
    simp_rw [h]
    exact combined_passage A ha hb ht A
  exact ⟨hμ, (identify_limit_chart A ha hb hp hc hh hd he hμ
    (criticalChart_limit A ha hb ht)).2⟩

/-- If the full three-point law has been identified independently by a
limit, the observed law and its recovered split are forced. -/
theorem identify_critical_limit {μ : ProbabilityMeasure Chart}
    (hμ : Tendsto (fun i => combined A localCode (centered (β i) (criticalScale (β i))
      (representative target (weyl_meas target) (β i) (ρ i)))) atTop (𝓝 μ)) :
    μ = combined A localCode (criticalChart A) ∧
    μ.toMeasure.map (split A localCode localCoefficient) =
      (gaussianLaw A.e).toMeasure.prod (criticalChart A).toMeasure := by
  obtain ⟨heq,hs,_⟩ := identify_limit_chart A ha hb hp hc hh hd he hμ
    (criticalChart_limit A ha hb ht)
  exact ⟨heq,hs⟩
end Limit

end DiskDet.TripleAction.Palm.MarkLimit.Block
end
