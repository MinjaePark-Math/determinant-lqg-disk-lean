import DiskDet.LocalLimit

/-! # From the raw length approximations to the critical disk split
The centering constants are arbitrary measurable functions. In particular
the near-critical normalization is invisible to the nonconstant moments.
-/
open Filter MeasureTheory Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1400000
namespace DiskDet.Sobolev
noncomputable section
namespace NearCritical
open ModeChange ModeChange.TranslationTail Readout
attribute [local instance] boundarySecondCountable boundaryBorel

variable {P : ProbabilityMeasure Record} {β : ℝ} {ζ : ℂ}

/-- Reconstruct the unscaled, possibly recentered, harmonic record. -/
def makeChart (β : ℝ) (c : Record → ℝ) (w : Record) : Chart :=
  (localCode (boundaryCharge β • field id harmonicImage w.1 + c w • oneImage), w.2)

theorem measurable_makeChart (β : ℝ) {c : Record → ℝ} (hc : Measurable c) :
    Measurable (makeChart β c) := by
  have hh := measurable_field id harmonicImage
  have hl := localCode.continuous.measurable
  unfold makeChart
  fun_prop

def inChart (β : ℝ) (P : ProbabilityMeasure Record) {c : Record → ℝ} (hc : Measurable c) :=
  P.map (measurable_makeChart β hc).aemeasurable

theorem law_series (hζ : IsPrimitiveRoot ζ 3) (h : Change.SubcriticalLaw β P) :
    ∀ᵐ w ∂P.toMeasure, Tendsto (fun n => partialSum harmonicImage n w.1)
      atTop (𝓝 (field id harmonicImage w.1)) := by
  have hβ := h.1
  have hq : 0 < boundaryCharge β := by linarith [charge_lower hβ]
  have hs : 0 ≤ speed (boundaryCharge β) β := by unfold speed; positivity
  filter_upwards [((h.translation hζ).conditional_tail (hζ.norm'_eq_one (by decide))
    hq hs 0).1] with w hw
  have he := hw.mapL observe
  simp only [map_smul] at he
  have hf : field id harmonicImage w.1 = _ := he.tendsto_sum_nat.limUnder_eq
  rw [hf]
  exact he.tendsto_sum_nat

theorem chart_harmonic (hζ : IsPrimitiveRoot ζ 3) (h : Change.SubcriticalLaw β P)
    {c : Record → ℝ} (hc : Measurable c) :
    ∀ᵐ z ∂(inChart β P hc).toMeasure, LocalHarmonic z.1 := by
  rw [inChart,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (p := fun z : Chart => LocalHarmonic z.1)
    (measurable_makeChart β hc).aemeasurable (isClosed_localHarmonic.preimage
      continuous_fst).measurableSet).mpr
  filter_upwards [law_series hζ h] with w hw
  apply (localHarmonic_code _).mpr
  refine WeakHarmonic.add (WeakHarmonic.smul ?_ _) (weakHarmonic_one.smul _)
  apply isClosed_weakHarmonic.mem_of_tendsto hw
  refine Eventually.of_forall fun n t => ?_
  simp only [partialSum,map_sum,map_smul,fun i => weakHarmonic_mode i t,
    smul_zero,Finset.sum_const_zero]

theorem chart_modes (B : SmoothBasis) (hζ : IsPrimitiveRoot ζ 3)
    (h : Change.SubcriticalLaw β P) {c : Record → ℝ} (hc : Measurable c) :
    modesLaw β (inChart β P hc) = P := by
  have hq : 0 < boundaryCharge β := by linarith [charge_lower h.1]
  apply ProbabilityMeasure.toMeasure_injective
  rw [modesLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  change ((Measure.dirac (1 / boundaryCharge β)).prod (inChart β P hc).toMeasure).map localModes = _
  rw [Measure.dirac_prod,Measure.map_map continuous_localModes.measurable
      measurable_prodMk_left,inChart,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (continuous_localModes.measurable.comp measurable_prodMk_left)
      (measurable_makeChart β hc)]
  conv_rhs => rw [← Measure.map_id (μ := P.toMeasure)]
  apply Measure.map_congr
  filter_upwards [law_series hζ h] with w hw
  refine Prod.ext ?_ rfl
  funext j
  have hm : readTest (moment j) (field id harmonicImage w.1) = w.1 j := by
    let p := probes B.e B.ortho
    change p.harmonic j _ = _
    apply tendsto_nhds_unique ((p.harmonic j).continuous.continuousAt.tendsto.comp hw)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with n hn
    simp [partialSum,map_sum,p.harmonic_w,mul_ite,hn]
  have ho : readTest (moment j) oneImage = 0 := (probes B.e B.ortho).harmonic_c j
  simp only [Function.comp_apply,makeChart,localModes,localRead_code,map_add,map_smul,
    smul_eq_mul,ho,mul_zero,add_zero,hm,id_eq]
  field_simp

/-- Only the joint field and length need be known to converge. The
harmonic support, the separated joint limit and the translation law at
criticality are all consequences. -/
theorem limit_from_lengths (B : SmoothBasis)
    {Q : ℕ → ProbabilityMeasure Record} {μ : ProbabilityMeasure Chart}
    {γ : ℕ → ℝ} {c : ℕ → Record → ℝ} (hc : ∀ i, Measurable (c i))
    (hζ : IsPrimitiveRoot ζ 3) (hγ : Tendsto γ atTop (𝓝 2))
    (hs : ∀ i, Change.SubcriticalLaw (γ i) (Q i))
    (h : Tendsto (fun i => combined B localCode (inChart (γ i) (Q i) (hc i))) atTop (𝓝 μ)) :
    ∃ ν : ProbabilityMeasure Chart,
      (∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1) ∧
      μ.toMeasure.map (split B localCode localCoefficient) =
        (gaussianLaw B.e).toMeasure.prod ν.toMeasure ∧
      Tendsto (fun i => (gaussianLaw B.e).prod (inChart (γ i) (Q i) (hc i)))
        atTop (𝓝 ((gaussianLaw B.e).prod ν)) ∧
      Tendsto Q atTop (𝓝 (modesLaw 2 ν)) ∧ Change.ChartLaw 2 (modesLaw 2 ν) ∧
      Formula (modesLaw 2 ν).toMeasure ζ 2 2 (-1) := by
  obtain ⟨ν,hν,he,_,hr,hj⟩ := local_split B (fun i => chart_harmonic hζ (hs i) (hc i)) h
  have ht : Tendsto Q atTop (𝓝 (modesLaw 2 ν)) :=
    (modesLaw_limit hγ hr).congr' (Eventually.of_forall fun i => chart_modes B hζ (hs i) (hc i))
  exact ⟨ν,hν,he,hj,ht,Or.inr ⟨rfl,γ,Q,hγ,ht,hs⟩,
    critical_formula ζ hγ ht fun i => (hs i).translation hζ⟩

end NearCritical

end
end DiskDet.Sobolev
