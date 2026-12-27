import DiskDet.MarkedRadialTranslation

/-! # Identifying the law in the three-point chart

It suffices to check the unmarked joint embedding at one positive bulk
charge. The comparison uses the same length normalization and Haar measure
on both sides. The three independent marks and the harmonic marginal can
then be recovered, including at the critical boundary charge.
-/
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization PerimeterDraw Sobolev UniformEmbedding
open ModeChange NearCritical SequenceLaw TwoCharge
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 140000

private def residualTest (A : SmoothBasis) (F : State → ℝ≥0∞) (s : State) :=
  F (residualPair A 1 s.1,s.2)

private theorem residualTest_meas (A : SmoothBasis) {F : State → ℝ≥0∞} (hF : Measurable F) :
    Measurable (residualTest A F) :=
  hF.comp (((residualPair_meas A 1).comp measurable_fst).prodMk measurable_snd)

private theorem residual_left (t : Triple) (A : SmoothBasis) {b : ℝ} (hb : 0 < b)
    {J : H0 → Perimeter} (hJ : Measurable J) {F : State → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂leftLaw t b hJ) =
      ∫⁻ w, markTest t (residualTest A F) (fullPair A J w) ∂diskLaw A 1 b := by
  have hm : Measurable (fullPair A J) :=
    measurable_localCode.prodMk (hJ.comp (measurable_extractHarmonic A.e))
  have hv : Measurable (fun s => markTest t F (residualPair A 1 s)) :=
    (markTest_meas t hF).comp (residualPair_meas A 1)
  rw [left_marked t _ hJ hF, left_marginal, ← remove_disk t A one_pos hb hJ,
    lintegral_map (markTest_meas t hF) (residualPair_meas A 1),lintegral_map hv hm]
  rfl

private theorem length_test (β L : ℝ) (ν : ProbabilityMeasure Chart)
    {H : Pair → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x, H x ∂(atLength β L ν).toMeasure) =
      ∫⁻ x, H (putLength L (coefficients β L,x)) ∂ν.toMeasure := by
  rw [atLength_eval, lintegral_map hH (put_meas β L)]

private theorem residual_right (t g : Triple) (A : SmoothBasis) (β L : ℝ)
    {ν : ProbabilityMeasure Chart} (hh : ∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1)
    {F : State → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, residualTest A F (reembed t g x) ∂fullAt A 1 β L ν) =
      ∫⁻ x, F (chartRecord t β ((L,g),x)) ∂ν.toMeasure := by
  let H : Pair → ℝ≥0∞ := fun y => F (y,pre t t g)
  have hH : Measurable H := hF.comp measurable_prodMk_right
  have hv : Measurable (fun x => F (reembed t g x)) := hF.comp (reembed_meas t g)
  exact (remove_chart t g A one_pos β L hh hH).trans (length_test β L ν hv)

/-- Project away the independent Dirichlet field in the marked formula.
The ordered marks and the entire boundary measure are left unchanged. -/
theorem marked_harmonic_records (t : Triple) (A : SmoothBasis) {β C : ℝ}
    (hb : 0 < β) {ν : ProbabilityMeasure Chart}
    (hh : ∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1)
    {J : H0 → Perimeter} (hJ : Measurable J) (h : MarkedFormula t β C ν J) :
    leftLaw t (boundaryCharge β) hJ =
      (records t C (2 + 4/β^2) ν).map (chartRecord t β) := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [residual_left t A (charge_positive hb) hJ hF, h A A 1 one_pos _ (residualTest_meas A hF),
    perimeter_exponent hb
    (show boundaryCharge β = 2/β + β/2 from rfl), lintegral_map hF (record_meas t β),
    chartRecord_integral t β C _ ν hF]
  apply lintegral_congr
  intro L
  apply lintegral_congr
  intro g
  exact residual_right t g A β L hh hF

/-- A candidate law can be compared before the three points are drawn.
The candidate and the marked reference can have different normalizing
constants a priori. The embedding identities force these to be equal. -/
theorem identify_candidate_chart (t : Triple) (A : SmoothBasis) {β C D p : ℝ}
    (hb : 0 < β) (hp : 0 < p) (hC : 0 < C) (hD : 0 < D)
    {ρ ν : ProbabilityMeasure Chart} (hr : ∀ᵐ z ∂ρ.toMeasure, LocalHarmonic z.1)
    (hd : ∀ᵐ z ∂ρ.toMeasure, NoAtoms z.2.toMeasure)
    (hn : ∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1)
    {J : H0 → Perimeter} (hJ : Measurable J)
    (hρ : OneCharge t A p β C ρ J) (hν : MarkedFormula t β D ν J) :
    C = D ∧ representative t (weyl_meas t) β ρ = ν := by
  have hr' := subcritical_product t hb hd hJ (ordinary_harmonic t A hp hb hr hJ hρ)
  exact chart_unique t hb hC hD (hr'.symm.trans (marked_harmonic_records t A hb hn hJ hν))

/-- Every diffuse harmonic law satisfying the marked formula is invariant
under drawing three fresh marks and returning to the selected chart. -/
theorem marked_chart_resampling (t : Triple) {β C : ℝ} (hb : 0 < β) (hc : 0 < C)
    {ν : ProbabilityMeasure Chart} (hh : ∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1)
    (hd : ∀ᵐ z ∂ν.toMeasure, NoAtoms z.2.toMeasure)
    {J : H0 → Perimeter} (hJ : Measurable J) (h : MarkedFormula t β C ν J) :
    representative t (weyl_meas t) β ν = ν := by
  obtain ⟨A⟩ := has_smooth_basis
  exact (identify_candidate_chart t A hb one_pos hc hc hh hd hh hJ
    (forget_marks h A A 1 one_pos) h).2

namespace Palm

/-- For a subcritical exponent, the comparison law is the explicit
perimeter-biased three-insertion law at the cube roots of unity. -/
theorem identify_subcritical_chart (A : SmoothBasis) {β C p : ℝ}
    (ha : 0 < β) (hb : β < 2) (hp : 0 < p) (hc : 0 < C)
    {ρ : ProbabilityMeasure Chart} (hh : ∀ᵐ z ∂ρ.toMeasure, LocalHarmonic z.1)
    (hd : ∀ᵐ z ∂ρ.toMeasure, NoAtoms z.2.toMeasure)
    (he : OneCharge target A p β C ρ (radialJ ha hb)) :
    C = diskConstant ha hb ∧ representative target (weyl_meas target) β ρ = radialChart ha hb :=
  identify_candidate_chart target A ha hp hc (diskConstant_pos ha hb) hh hd (chart_harmonic ha hb)
    (radialJ_meas ha hb) he (radial_marked ha hb)

/-- Compare limits without assuming that the candidate limit already has
an independent bulk field. Only the sum and its boundary measure have to
converge in the candidate chart. The reference convergence concerns the
harmonic part and length. Both charts use the same near-critical shift. -/
theorem identify_limit_chart (A : SmoothBasis) {β C p : ℕ → ℝ}
    (ha : ∀ i, 0 < β i) (hb : ∀ i, β i < 2)
    (hp : ∀ i, 0 < p i) (hc : ∀ i, 0 < C i)
    {ρ : ℕ → ProbabilityMeasure Chart} {μ ν : ProbabilityMeasure Chart}
    (hh : ∀ i, ∀ᵐ z ∂(ρ i).toMeasure, LocalHarmonic z.1)
    (hd : ∀ i, ∀ᵐ z ∂(ρ i).toMeasure, NoAtoms z.2.toMeasure)
    (he : ∀ i, OneCharge target A (p i) (β i) (C i) (ρ i) (radialJ (ha i) (hb i)))
    (hμ : Tendsto (fun i => combined A localCode (centered (β i) (criticalScale (β i))
      (representative target (weyl_meas target) (β i) (ρ i)))) atTop (𝓝 μ))
    (hν : Tendsto (fun i => centered (β i) (criticalScale (β i))
      (radialChart (ha i) (hb i))) atTop (𝓝 ν)) :
    μ = combined A localCode ν ∧
      μ.toMeasure.map (split A localCode localCoefficient) =
        (gaussianLaw A.e).toMeasure.prod ν.toMeasure ∧
      Tendsto (fun i => (gaussianLaw A.e).prod (centered (β i) (criticalScale (β i))
        (representative target (weyl_meas target) (β i) (ρ i)))) atTop
        (𝓝 ((gaussianLaw A.e).prod ν)) := by
  have heq (i : ℕ) := (identify_subcritical_chart A (ha i) (hb i) (hp i) (hc i)
    (hh i) (hd i) (he i)).2
  simp_rw [heq] at hμ ⊢
  obtain ⟨σ,_,hs,hm,hl,hj⟩ := local_split A
    (fun i => centered_harmonic (β i) (criticalScale (β i)) (chart_harmonic (ha i) (hb i))) hμ
  have e : σ = ν := tendsto_nhds_unique hl hν
  subst σ
  exact ⟨hm,hs,hj⟩

end Palm
end DiskDet.TripleAction
end
