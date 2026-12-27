import DiskDet.ModeChangeTail
import DiskDet.ProjectionLimit
import DiskDet.SequenceLaw

/-! Under an arbitrary probability tilt in the retained modes, the independent
bulk tail keeps its law. The two-sided high-mode translations control the
harmonic tail. This gives a projection approximation for both disk laws. -/
open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
noncomputable section
namespace DiskDet.ModeChange
variable {Ω A E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P]

theorem retain_independent {low : Ω → A} (hm : Measurable low)
    {R : Ω → ℝ≥0∞} (hR : Measurable R) (hi : IndepFun R low P)
    {F : A → ℝ≥0∞} (hF : Measurable F)
    (hp : IsProbabilityMeasure (P.withDensity (fun ω => F (low ω)))) :
    (∫⁻ ω, R ω ∂P.withDensity (fun ω => F (low ω))) = ∫⁻ ω, R ω ∂P := by
  have hu := hp.measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  have hi' := (indepFun_iff_map_prod_eq_prod_map_map hR.aemeasurable hm.aemeasurable).mp hi
  have h : (P.map low).withDensity F Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_map hF hm]
    exact hu
  have hg : Measurable (fun z : ℝ≥0∞ × A => F z.2) := hF.comp measurable_snd
  have eq := SequenceLaw.map_density_comp P (hR.prodMk hm) hg
  rw [hi', ← prod_withDensity_right hF] at eq
  have hl := congrArg (Measure.map Prod.fst) eq
  rw [Measure.map_fst_prod, h, one_smul, Measure.map_map measurable_fst (hR.prodMk hm)] at hl
  have hl' : P.map R = (P.withDensity (fun ω => F (low ω))).map R := hl
  have hh := congrArg (fun μ : Measure ℝ≥0∞ => ∫⁻ x, x ∂μ) hl'
  dsimp only at hh
  have mid : Measurable (fun x : ℝ≥0∞ => x) := measurable_id
  rw [lintegral_map mid hR, lintegral_map mid hR] at hh
  exact hh.symm

/-- The deterministic comparison is the squared triangle inequality followed
by the harmonic Parseval bound and the inclusion into the observed space.
The variable bulk includes the fixed constant for the squared bulk error. -/
structure Remainder (P : Measure Ω) (M : ℕ) (low : Ω → A) (X U : Ω → E) (b C : ℝ) where
  bulk : Ω → ℝ≥0∞
  bulk_meas : Measurable bulk
  independent : IndepFun bulk low P
  x : ℕ → Ω → ℝ
  y : ℕ → Ω → ℝ
  mx : ∀ j, Measurable (x j)
  my : ∀ j, Measurable (y j)
  dx : ∀ j, Shift P low (x j) b
  ex : ∀ j, Shift P low (-(x j)) b
  dy : ∀ j, Shift P low (y j) b
  ey : ∀ j, Shift P low (-(y j)) b
  compare : ∀ᵐ ω ∂P, ENNReal.ofReal (dist (U ω) (X ω) ^ 2) ≤
    bulk ω + ENNReal.ofReal C * (halfTail M x ω + halfTail M y ω)

variable {M : ℕ} {low : Ω → A} {X U : Ω → E} {b C : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem Remainder.estimate (D : Remainder P M low X U b C)
    (hm : Measurable low) {F : A → ℝ≥0∞} (hF : Measurable F)
    (hp : IsProbabilityMeasure (P.withDensity (fun ω => F (low ω)))) :
    (∫⁻ ω, ENNReal.ofReal (dist (U ω) (X ω) ^ 2) ∂P.withDensity (fun ω => F (low ω))) ≤
      (∫⁻ ω, D.bulk ω ∂P) + ENNReal.ofReal C *
        ENNReal.ofReal (4 * Real.pi * Real.exp b / (M + 1)) := by
  refine (lintegral_mono_ae ((withDensity_absolutelyContinuous P _).ae_le D.compare)).trans ?_
  rw [lintegral_add_left D.bulk_meas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    retain_independent hm D.bulk_meas D.independent hF hp]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (tilted_tail M D.mx D.my D.dx D.ex D.dy D.ey hm hF hp (ae_of_all _ fun _ => le_rfl))
    (zero_le _))

variable {l : Filter ι} {K : ι → ℕ} {A' : ι → Type*} [∀ i, MeasurableSpace (A' i)]
  {L : ∀ i, Ω → A' i} {V : ι → Ω → E}

theorem remainder_limit (hK : Tendsto K l atTop)
    (D : ∀ i, Remainder P (K i) (L i) X (V i) b C)
    (hm : ∀ i, Measurable (L i)) (hX : Measurable X) (hV : ∀ i, Measurable (V i))
    (hbulk : Tendsto (fun i => ∫⁻ ω, (D i).bulk ω ∂P) l (𝓝 0))
    {F : ∀ i, A' i → ℝ≥0∞} (hF : ∀ i, Measurable (F i))
    (hp : ∀ i, IsProbabilityMeasure (P.withDensity (fun ω => F i (L i ω))))
    (r : ℝ) (hr : 0 < r) :
    Tendsto (fun i => (P.withDensity (fun ω => F i (L i ω)))
      {ω | r ≤ dist (V i ω) (X ω)}) l (𝓝 0) := by
  apply ProjectionLimit.tail_of_square _ hX hV _ r hr
  have ht : Tendsto (fun i => ENNReal.ofReal (4 * Real.pi * Real.exp b / (K i + 1))) l (𝓝 0) :=
    tail_tendsto (b := b) hK (fun i => le_refl _)
  have hs := hbulk.add (ENNReal.Tendsto.const_mul ht (Or.inr (ENNReal.ofReal_ne_top (r := C))))
  simp only [mul_zero, add_zero] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le _)
    (fun i => (D i).estimate (hm i) (hF i) (hp i))

end DiskDet.ModeChange
