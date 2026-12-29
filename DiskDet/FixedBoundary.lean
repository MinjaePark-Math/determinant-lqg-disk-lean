import DiskDet.CenteredField

/-! Proposition 4.1 and Theorem 1.8(i) on a split disk law. The weight is
a function of the observed field. The proof recovers the coordinates using
continuous probes and requires only almost-sure annihilation of the background. -/

open Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal
namespace DiskDet.FixedBoundary
open TwoCharge SequenceLaw Gaussian Readout
noncomputable section

variable {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace B] [PseudoMetrizableSpace B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B]

/-- The law of (harmonic field + independent bulk field, perimeter record). -/
def disk (v : ℕ → E) (ρ : ProbabilityMeasure (E × B)) (μ : Measure TwoCharge.Seq)
    [IsProbabilityMeasure μ] : ProbabilityMeasure (E × B) :=
  (ρ.prod (block v μ)).map (show Measurable (fun z : (E × B) × E =>
    (z.1.1 + z.2, z.1.2)) by fun_prop).aemeasurable

def observe (v : ℕ → E) (z : (E × B) × TwoCharge.Seq) : E × B :=
  (z.1.1 + field id v z.2, z.1.2)

omit [TopologicalSpace B] [PseudoMetrizableSpace B] [SecondCountableTopology B] [BorelSpace B] in
theorem measurable_observe (v : ℕ → E) : Measurable (observe (B := B) v) :=
  ((measurable_fst.comp measurable_fst).add ((measurable_field id v).comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_fst)

omit [PseudoMetrizableSpace B] [BorelSpace B] in
theorem disk_eq (v : ℕ → E) (ρ : ProbabilityMeasure (E × B)) (μ : Measure TwoCharge.Seq)
    [IsProbabilityMeasure μ] :
    (disk v ρ μ).toMeasure = (ρ.toMeasure.prod μ).map (observe v) := by
  rw [disk, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  change (ρ.toMeasure.prod (μ.map (field id v))).map _ = _
  have eq := Measure.map_prod_map ρ.toMeasure μ measurable_id (measurable_field id v)
  rw [Measure.map_id] at eq
  rw [eq, Measure.map_map (by fun_prop) (measurable_id.prodMap (measurable_field id v))]
  rfl

def coefficients (probe : ℕ → E →L[ℝ] ℝ) (y : E) : TwoCharge.Seq := fun i => probe i y

omit [CompleteSpace E] [SecondCountableTopology E] in
theorem measurable_coefficients (probe : ℕ → E →L[ℝ] ℝ) : Measurable (coefficients probe) :=
  measurable_pi_lambda _ (fun i => (probe i).continuous.measurable)

/-- No left-inverse assumption on realizations of the infinite random series. -/
theorem recover_bulk (v : ℕ → E) (hv : Summable fun j => ‖v j‖^2)
    (probe : ℕ → E →L[ℝ] ℝ) (dual : ∀ i j, probe i (v j) = if i = j then 1 else 0)
    {p : ℝ} (hp : 0 < p) :
    ∀ᵐ x ∂source p, coefficients probe (field id v x) = x := by
  have he : source p = (source 1).map (scale (1/p)) :=
    (full_transport_law (by norm_num) hp).symm
  rw [he, standard_source]
  apply (ae_map_iff (p := fun x => coefficients probe (field id v x) = x) (show Measurable (scale (1/p)) by unfold scale; fun_prop).aemeasurable
    (measurableSet_eq_fun ((measurable_coefficients probe).comp (measurable_field id v)) measurable_id)).mpr
  filter_upwards [Quenched.gaussian_partial_ae v hv] with x hx
  let z := (∑' j, Series.mode (GaussianSeries.coord j) (v j) : Lp E 2 (Loops.coordinateLaw 1)) x
  change Tendsto (fun n => partialSum v (id n) x) atTop (𝓝 z) at hx
  rw [field_scale id v x hx]
  funext i
  change probe i ((1/p) • z) = _
  have ht := (probe i).continuous.continuousAt.tendsto.comp (hx.const_smul (1/p))
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  simp [partialSum, scale, map_sum, dual, mul_ite, hn]

/-- The normalized density on observations from (disk-definition). -/
def weight (probe : ℕ → E →L[ℝ] ℝ) (N : ℕ) (p q : ℝ) (y : E × B) : ℝ≥0∞ :=
  ENNReal.ofReal ((q/p)^N * anomaly (firstModes N (coefficients probe y.1)) ^ (3 * (q^2-p^2)))

omit [PseudoMetrizableSpace B] [BorelSpace B] in
/-- Weighting the observed disk by the projected determinant gives exactly
the mixed Gaussian coupling with the original independent background. -/
theorem weighted_disk (v : ℕ → E) (hv : Summable fun j => ‖v j‖^2)
    (probe : ℕ → E →L[ℝ] ℝ) (dual : ∀ i j, probe i (v j) = if i = j then 1 else 0)
    (ρ : ProbabilityMeasure (E × B)) (harm : ∀ᵐ z ∂ρ.toMeasure, ∀ i, probe i z.1 = 0)
    (N : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (disk v ρ (source p)).toMeasure.withDensity (weight probe N p q) = (disk v ρ (mixed N p q)).toMeasure := by
  have hw : weight (B := B) probe N p q = cutoff N p q ∘ coefficients probe ∘ Prod.fst := by
    funext y
    simp only [weight, Function.comp_apply, cutoff, scalar_likelihood]
  have hm : Measurable (cutoff N p q ∘ coefficients probe ∘ (Prod.fst : E × B → E)) :=
    (cutoff_measurable N p q).comp ((measurable_coefficients probe).comp measurable_fst)
  rw [disk_eq, disk_eq, hw, map_density_comp _ (measurable_observe (B := B) v) hm]
  have heq : ((cutoff N p q ∘ coefficients probe ∘ Prod.fst) ∘ observe v) =ᵐ[ρ.toMeasure.prod (source p)]
      (fun z => cutoff N p q z.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae harm,
      Measure.quasiMeasurePreserving_snd.ae (recover_bulk v hv probe dual hp)] with z hz hx
    apply congrArg (cutoff N p q)
    funext i
    change probe i (z.1.1 + field id v z.2) = z.2 i
    rw [map_add, hz i, zero_add]
    exact congrFun hx i
  rw [withDensity_congr_ae heq, ← prod_withDensity_right (cutoff_measurable N p q),
    weighted_sequence hp hq]

/-- The two conclusions for the retained perimeter and the *joint* weak limit.
The first equality in the conjunction identifies every term of the probability sequence. -/
theorem fixed_boundary (v : ℕ → E) (hv : Summable fun j => ‖v j‖^2)
    (probe : ℕ → E →L[ℝ] ℝ) (dual : ∀ i j, probe i (v j) = if i = j then 1 else 0)
    (ρ : ProbabilityMeasure (E × B)) (harm : ∀ᵐ z ∂ρ.toMeasure, ∀ i, probe i z.1 = 0)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∃ P : ℕ → ProbabilityMeasure (E × B),
      (∀ N, (P N).toMeasure = (disk v ρ (source p)).toMeasure.withDensity (weight probe N p q)) ∧
      (∀ N, (P N).toMeasure.map Prod.snd = ρ.toMeasure.map Prod.snd) ∧
      Tendsto P atTop (𝓝 (disk v ρ (source q))) := by
  refine ⟨fun N => disk v ρ (mixed N p q), fun N => (weighted_disk v hv probe dual ρ harm N hp hq).symm,
    ?_, ?_⟩
  · intro N
    rw [disk_eq, Measure.map_map measurable_snd (measurable_observe v)]
    change ((ρ.toMeasure.prod (mixed N p q)).map (Prod.snd ∘ Prod.fst)) = _
    rw [← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  · exact Boundary.joint_reconstruction_limit (fun _ => ρ) _ tendsto_const_nhds
      (block_limit v hv hp hq) (observe := fun z => (z.1.1 + z.2, z.1.2)) (by fun_prop)

end
end DiskDet.FixedBoundary
