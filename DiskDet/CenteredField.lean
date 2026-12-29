import DiskDet.TwoCharge
import DiskDet.Quenched
import DiskDet.Boundary

/-! The common field reconstruction in Theorem 1.4. The Hilbert space can be
any separable real Hilbert space. Both series are read along the full sequence,
with no dependence of the observation on the cutoffs or the charges. -/

open Filter MeasureTheory ProbabilityTheory Topology TopologicalSpace
open scoped ENNReal BoundedContinuousFunction

namespace DiskDet.TwoCharge
open SequenceLaw Readout
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

instance source_prob (q : ℝ) : IsProbabilityMeasure (source q) := by unfold source; infer_instance
instance mixed_prob (n : ℕ) (p q : ℝ) : IsProbabilityMeasure (mixed n p q) := by
  unfold mixed
  infer_instance
instance constant_sfinite (b : ℝ) : SFinite (constantLaw b) := by unfold constantLaw; infer_instance

def block (v : ℕ → E) (μ : Measure Seq) [IsProbabilityMeasure μ] : ProbabilityMeasure E :=
  ⟨μ.map (field id v), Measure.isProbabilityMeasure_map (measurable_field id v).aemeasurable⟩

theorem measurable_head_scale (a b : ℝ) (n : ℕ) : Measurable (splice a b n) := by
  apply measurable_pi_lambda
  intro j
  by_cases hj : j < n <;> simp [splice, hj] <;> fun_prop

theorem standard_source : source 1 = Loops.coordinateLaw 1 := by
  simp [source, Loops.coordinateLaw, Gaussian.variance]

/-- At any pair of positive charges the entire field converges, including the
source tail left unweighted at each finite stage. -/
theorem block_limit (v : ℕ → E) (hv : Summable fun j => ‖v j‖^2)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun n => block v (mixed n p q)) atTop (𝓝 (block v (source q))) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  have hf : Measurable (fun x => F (field id v x)) :=
    F.continuous.measurable.comp (measurable_field id v)
  have hsc : Measurable (scale (1/q)) := by unfold scale; fun_prop
  have hqmap : source q = (source 1).map (scale (1/q)) :=
    (full_transport_law (by norm_num) hq).symm
  have mix (n : ℕ) : mixed n p q = (source 1).map (splice (1/p) (1/q) n) := by
    rw [← weighted_sequence hp hq, weighted_splice_law _ hp hq]
  change Tendsto (fun n => ∫ y, F y ∂(mixed n p q).map (field id v)) atTop
    (𝓝 (∫ y, F y ∂(source q).map (field id v)))
  simp_rw [integral_map (measurable_field id v).aemeasurable F.continuous.aestronglyMeasurable,
    mix, hqmap, integral_map hsc.aemeasurable hf.aestronglyMeasurable,
    integral_map (measurable_head_scale _ _ _).aemeasurable hf.aestronglyMeasurable]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
  · exact fun n => (hf.comp (measurable_head_scale _ _ _)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => ae_of_all _ (fun _ => F.norm_coe_le_norm _)
  · rw [standard_source]
    filter_upwards [Quenched.gaussian_partial_ae v hv] with x hx
    let z := (∑' j, Series.mode (GaussianSeries.coord j) (v j) : Lp E 2 (Loops.coordinateLaw 1)) x
    change Tendsto (fun n => partialSum v (id n) x) atTop (𝓝 z) at hx
    simp_rw [field_splice id strictMono_id v x hx, field_scale id v x hx]
    apply F.continuous.continuousAt.tendsto.comp
    have h := (tendsto_const_nhds (x := (1/p) • z)).add (hx.const_smul (1/q - 1/p))
    simpa only [sub_smul, add_sub_cancel, id_eq] using h

def addBlocks (v w : ℕ → E) (x : Seq × Seq) : E := field id v x.1 + field id w x.2

theorem measurable_addBlocks (v w : ℕ → E) : Measurable (addBlocks v w) :=
  ((measurable_field id v).comp measurable_fst).add ((measurable_field id w).comp measurable_snd)

def centered (v w : ℕ → E) (μ ν : Measure Seq) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ProbabilityMeasure E :=
  ((block v μ).prod (block w ν)).map
    (show Measurable (fun z : E × E => z.1 + z.2) by fun_prop).aemeasurable

theorem centered_eq (v w : ℕ → E) (μ ν : Measure Seq) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    (centered v w μ ν).toMeasure = (μ.prod ν).map (addBlocks v w) := by
  rw [centered, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  change ((μ.map (field id v)).prod (ν.map (field id w))).map _ = _
  rw [Measure.map_prod_map _ _ (measurable_field id v) (measurable_field id w),
    Measure.map_map (by fun_prop) ((measurable_field id v).prodMap (measurable_field id w))]
  rfl

/-- The product decomposition in part (i), after observing the centered field. -/
theorem joint_law (v w : ℕ → E) (N M : ℕ) {p q b d : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (hd : 0 < d) :
    ((reference p b).withDensity (tilt N M p q b d)).map (Prod.map (addBlocks v w) id) =
      (centered v w (mixed N p q) (mixed (2*M) b d)).toMeasure.prod (constantLaw d) := by
  rw [weighted_reference N M hp hq hb hd, centered_eq,
    ← Measure.map_prod_map _ _ (measurable_addBlocks v w) measurable_id, Measure.map_id]

/-- Part (ii) along any filter, so the cutoffs may diverge at arbitrary relative rates. -/
theorem centered_limit (v w : ℕ → E) (hv : Summable fun j => ‖v j‖^2)
    (hw : Summable fun j => ‖w j‖^2) {p q b d : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (hd : 0 < d)
    {ι : Type*} {l : Filter ι} {N M : ι → ℕ} (hN : Tendsto N l atTop) (hM : Tendsto M l atTop) :
    Tendsto (fun i => centered v w (mixed (N i) p q) (mixed (2*M i) b d)) l
      (𝓝 (centered v w (source q) (source d))) := by
  have h2 : Tendsto (fun i => 2 * M i) l atTop :=
    tendsto_atTop_mono (fun i => by omega) hM
  exact Boundary.joint_reconstruction_limit _ _ ((block_limit v hv hp hq).comp hN)
    ((block_limit w hw hb hd).comp h2) (continuous_fst.add continuous_snd)

end
end DiskDet.TwoCharge
