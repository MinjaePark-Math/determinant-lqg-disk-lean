import DiskDet.Unrestricted
import DiskDet.FixedBoundary
import DiskDet.Singularity

/-!
# Recovering both mode sequences and the additive constant from a full field

The probes below only have to be dual on individual deterministic modes. In
particular the harmonic probes have no prescribed values on the bulk modes.
They are applied after subtraction of the reconstructed interior. Continuous
linear extensions of the probes on the harmonic subspace therefore suffice.
-/

open Filter MeasureTheory Topology
namespace DiskDet.TwoCharge
open Readout SequenceLaw FixedBoundary
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- Deterministic duality identities for the probes used in the disk decomposition. -/
structure Probes (v w : ℕ → E) (c : E) where
  bulk : ℕ → E →L[ℝ] ℝ
  harmonic : ℕ → E →L[ℝ] ℝ
  constant : E →L[ℝ] ℝ
  bulk_v : ∀ i j, bulk i (v j) = if i = j then 1 else 0
  bulk_w : ∀ i j, bulk i (w j) = 0
  bulk_c : ∀ i, bulk i c = 0
  harmonic_w : ∀ i j, harmonic i (w j) = if i = j then 1 else 0
  harmonic_c : ∀ i, harmonic i c = 0
  constant_w : ∀ j, constant (w j) = 0
  constant_c : constant c = 1

variable {v w : ℕ → E} {c : E}

/-- A single decoder works at all positive charges. -/
def decode (P : Probes v w c) (y : E) : Sample :=
  let x := coefficients P.bulk y
  let h := y - field id v x
  ((x, coefficients P.harmonic h), P.constant h)

theorem measurable_decode (P : Probes v w c) : Measurable (decode P) := by
  have hx := measurable_coefficients P.bulk
  have hh := measurable_id.sub ((measurable_field id v).comp hx)
  exact (hx.prodMk ((measurable_coefficients P.harmonic).comp hh)).prodMk
    (P.constant.continuous.measurable.comp hh)

/-- Annihilation on the individual modes extends to the random sum. -/
theorem annihilate_series (w : ℕ → E) (hw : Summable fun j => ‖w j‖^2)
    (f : E →L[ℝ] ℝ) (hf : ∀ j, f (w j) = 0) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ y ∂source b, f (field id w y) = 0 := by
  have he : source b = (source 1).map (scale (1/b)) :=
    (full_transport_law (by norm_num) hb).symm
  rw [he, standard_source]
  apply (ae_map_iff (p := fun y => f (field id w y) = 0)
    (show Measurable (scale (1/b)) by unfold scale; fun_prop).aemeasurable
    (measurableSet_eq_fun (f.continuous.measurable.comp (measurable_field id w))
      measurable_const)).mpr
  filter_upwards [Quenched.gaussian_partial_ae w hw] with x hx
  let z := (∑' j, Series.mode (GaussianSeries.coord j) (w j) : Lp E 2 (Loops.coordinateLaw 1)) x
  change Tendsto (fun n => partialSum w (id n) x) atTop (𝓝 z) at hx
  rw [field_scale id w x hx]
  apply tendsto_nhds_unique (f.continuous.continuousAt.tendsto.comp (hx.const_smul (1/b)))
  simpa only [Function.comp_def, partialSum, map_smul, map_sum, hf, smul_zero,
    Finset.sum_const_zero] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))

/-- Both sequences and the additive constant are recovered from the field alone. -/
theorem decode_realize_ae (P : Probes v w c) (hv : Summable fun j => ‖v j‖^2)
    (hw : Summable fun j => ‖w j‖^2) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    (decode P ∘ realize v w c) =ᵐ[reference p b] id := by
  have hB := recover_bulk v hv P.bulk P.bulk_v hp
  have hH := recover_bulk w hw P.harmonic P.harmonic_w hb
  have hA : ∀ᵐ x ∂source b, ∀ i, P.bulk i (field id w x) = 0 :=
    ae_all_iff.mpr fun i => annihilate_series w hw (P.bulk i) (P.bulk_w i) hb
  have hC := annihilate_series w hw P.constant P.constant_w hb
  unfold reference
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hB),
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae hH),
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae hA),
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae hC)]
      with z hBz hHz hAz hCz
  have h1 : coefficients P.bulk (realize v w c z) = z.1.1 := by
    funext i
    simp only [coefficients, realize, addBlocks, map_add, hAz i, map_smul, P.bulk_c,
      smul_zero, add_zero]
    exact congrFun hBz i
  have h2 : realize v w c z - field id v z.1.1 = field id w z.1.2 + z.2 • c := by
    unfold realize addBlocks
    abel
  have h3 : coefficients P.harmonic (field id w z.1.2 + z.2 • c) = z.1.2 := by
    funext i
    simp only [coefficients, map_add, map_smul, P.harmonic_c, smul_zero, add_zero]
    exact congrFun hHz i
  simp only [Function.comp_apply, decode, h1, h2, h3, map_add, map_smul,
    hCz, P.constant_c, zero_add, smul_eq_mul, mul_one, id_eq]

end
end DiskDet.TwoCharge
