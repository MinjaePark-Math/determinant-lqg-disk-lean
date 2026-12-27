import DiskDet.TranslationDensity

/-! # Critical limit of the explicit perimeter expectations

After the translation formula on pairs, the remaining convergence input
for Lemma C.2 is weak convergence of the retained coefficient distributions.
At the endpoint the integral defining the correction is the expectation
of the reciprocal perimeter.
-/

open Filter MeasureTheory Topology
noncomputable section
namespace DiskDet.ModeChange.TranslationTail
open SequenceLaw

/-- The law of the retained coefficients of the pair. -/
def prefixLaw (P : Measure State) [IsProbabilityMeasure P] (M : ℕ) :
    ProbabilityMeasure (Vec (2*M)) :=
  ⟨P.map (fun w => firstModes (2*M) w.1),
    Measure.isProbabilityMeasure_map ((measurable_firstModes _).comp measurable_fst).aemeasurable⟩

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {ζ : ℂ} {P : Measure State} [IsProbabilityMeasure P]
  {Q : ι → Measure State} [∀ i, IsProbabilityMeasure (Q i)]

/-- The translation formulas imply local uniform convergence of the explicit
expectations as soon as the finite-dimensional prefix laws converge weakly.
The charge relations and the exponent are imposed at the physical values. -/
theorem critical_expectations (M : ℕ) (hζ : IsPrimitiveRoot ζ 3)
    (β : ι → ℝ) (hpos : ∀ i, 0 < β i) (hβ : Tendsto β l (𝓝 2))
    (hcrit : Formula P ζ 2 2 (-1))
    (hseq : ∀ i, Formula (Q i) ζ (boundaryCharge (β i))
      (speed (boundaryCharge (β i)) (β i)) (4 / (β i)^2 - 2))
    (hweak : Tendsto (fun i => prefixLaw (Q i) M) l (𝓝 (prefixLaw P M))) :
    TendstoLocallyUniformly
      (fun i => expectedPower (K := 2*M) (Q i) (speed (boundaryCharge (β i)) (β i))
        (4 / (β i)^2 - 2)) (expectedPower P 2 (-1)) l := by
  let c : Charges := ⟨1, 2, 2, by norm_num, by norm_num⟩
  let b (i : ι) : Charges := ⟨1, boundaryCharge (β i), β i, by norm_num,
    lt_of_lt_of_le (by norm_num) (charge_lower (hpos i))⟩
  have hs : 2 = speed c.r c.β := by norm_num [c, speed]
  have hs' (i : ι) : speed (boundaryCharge (β i)) (β i) = speed (b i).r (b i).β := rfl
  let d := hcrit.translation (a := c) hζ hs M
  let a (i : ι) := (hseq i).translation (a := b i) hζ (hs' i) M
  have hc : d.PerimeterModel c :=
    hcrit.perimeterModel (a := c) hζ hs M (by norm_num [c])
      (by norm_num [c, boundaryCharge]) (by norm_num [c])
  have ha (i : ι) : (a i).PerimeterModel (b i) :=
    (hseq i).perimeterModel (a := b i) hζ (hs' i) M (hpos i) rfl rfl
  have ht := d.critical_correction_limit a c b hc ha rfl hβ hweak
  have he : d.correction = expectedPower P 2 (-1) := hcrit.correction_eq (a := c) hζ hs M
  have he' (i : ι) : (a i).correction =
      expectedPower (Q i) (speed (boundaryCharge (β i)) (β i)) (4 / (β i)^2 - 2) :=
    (hseq i).correction_eq (a := b i) hζ (hs' i) M
  simpa only [he, he'] using ht

theorem critical_reciprocal (P : Measure State) {K : ℕ} (v : Vec K) :
    expectedPower P 2 (-1) v =
      ∫ w : State, (∫ z : Boundary,
        Real.exp (2 * Translation.evaluate (v - firstModes K w.1) z) ∂length w)⁻¹ ∂P := by
  simp only [expectedPower, Real.rpow_neg_one]

/-- The weak convergence hypothesis can be given once on the full
sequence of disk coefficients, with no topology on the length variable. -/
def coefficientLaw (P : Measure State) [IsProbabilityMeasure P] :
    ProbabilityMeasure (ℕ → ℝ) :=
  ⟨P.map Prod.fst, Measure.isProbabilityMeasure_map measurable_fst.aemeasurable⟩

omit [l.IsCountablyGenerated] in
theorem prefixLaw_tendsto (M : ℕ)
    (hweak : Tendsto (fun i => coefficientLaw (Q i)) l (𝓝 (coefficientLaw P))) :
    Tendsto (fun i => prefixLaw (Q i) M) l (𝓝 (prefixLaw P M)) := by
  have hc : Continuous (firstModes (2*M)) := by
    unfold firstModes
    fun_prop
  have he (R : Measure State) [IsProbabilityMeasure R] :
      (coefficientLaw R).map hc.measurable.aemeasurable = prefixLaw R M := by
    apply Subtype.ext
    change (R.map Prod.fst).map (firstModes (2*M)) = _
    exact Measure.map_map hc.measurable measurable_fst
  simpa only [he] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hweak hc

end DiskDet.ModeChange.TranslationTail
