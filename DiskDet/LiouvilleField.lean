import DiskDet.FullFieldRecovery

/-! Theorem 1.4 in the Hilbert series model, now with the likelihood applied
to the field itself. In particular, the law on the left of the integral
limit is defined by weighting the original law on E. -/

open Filter MeasureTheory Topology
open scoped ENNReal BoundedContinuousFunction
namespace DiskDet.TwoCharge
open SequenceLaw
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {v w : ℕ → E} {c : E}

def liouville (v w : ℕ → E) (c : E) (p b : ℝ) : Measure E :=
  (reference p b).map (realize v w c)

def weighted (P : Probes v w c) (N M : ℕ) (p q b d : ℝ) : Measure E :=
  (liouville v w c p b).withDensity (tilt N M p q b d ∘ decode P)

theorem weighted_eq (P : Probes v w c) (hv : Summable fun j => ‖v j‖^2)
    (hw : Summable fun j => ‖w j‖^2) (N M : ℕ) {p q b d : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (hd : 0 < d) :
    weighted P N M p q b d =
      ((reference p b).withDensity (tilt N M p q b d)).map (realize v w c) := by
  rw [weighted, liouville, map_density_comp _ (measurable_realize v w c)
    ((tilt_measurable N M hp hq hb hd).comp (measurable_decode P))]
  exact congrArg (Measure.map (realize v w c)) (withDensity_congr_ae
    ((decode_realize_ae P hv hw hp hb).fun_comp (tilt N M p q b d)))

theorem decode_law (P : Probes v w c) (hv : Summable fun j => ‖v j‖^2)
    (hw : Summable fun j => ‖w j‖^2) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    (liouville v w c p b).map (decode P) = reference p b := by
  rw [liouville, Measure.map_map (measurable_decode P) (measurable_realize v w c),
    Measure.map_congr (decode_realize_ae P hv hw hp hb), Measure.map_id]

theorem weighted_decode (P : Probes v w c) (hv : Summable fun j => ‖v j‖^2)
    (hw : Summable fun j => ‖w j‖^2) (N M : ℕ) {p q b d : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (hd : 0 < d) :
    (weighted P N M p q b d).map (decode P) = (reference p b).withDensity (tilt N M p q b d) := by
  rw [weighted, ← map_density_comp _ (measurable_decode P) (tilt_measurable N M hp hq hb hd),
    decode_law P hv hw hp hb]

/-- Parts (i), (ii) and (iii) together. The two axes of the filter can
advance independently. The hypotheses concern only deterministic modes,
their dual probes, and parameters, with the determinant evaluated via Input A. -/
theorem determinant_weighting (P : Probes v w c)
    (hv : Summable fun j => ‖v j‖^2) (hw : Summable fun j => ‖w j‖^2)
    {p q b d : ℝ} (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (hd : 0 < d)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {N M : ι → ℕ} (hN : Tendsto N l atTop) (hM : Tendsto M l atTop) :
    (∀ n m, (weighted P n m p q b d).map (retained n m ∘ decode P) =
      (liouville v w c q d).map (retained n m ∘ decode P)) ∧
    (∀ n m, (weighted P n m p q b d).map (Prod.map (addBlocks v w) id ∘ decode P) =
      (centered v w (mixed n p q) (mixed (2*m) b d)).toMeasure.prod (constantLaw d)) ∧
    Tendsto (fun i => centered v w (mixed (N i) p q) (mixed (2*M i) b d)) l
      (𝓝 (centered v w (source q) (source d))) ∧
    ∀ F : E →ᵇ ℝ, Bornology.IsBounded (Function.support F) →
      Tendsto (fun i => ∫ y, F y ∂weighted P (N i) (M i) p q b d) l
        (𝓝 (∫ y, F y ∂liouville v w c q d)) := by
  refine ⟨?_, ?_, centered_limit v w hv hw hp hq hb hd hN hM, ?_⟩
  · intro n m
    have hr : Measurable (retained n m) :=
      ((measurable_firstModes _).prodMap (measurable_firstModes _)).prodMap measurable_id
    rw [← Measure.map_map hr (measurable_decode P), ← Measure.map_map hr (measurable_decode P),
      weighted_decode P hv hw n m hp hq hb hd, decode_law P hv hw hq hd]
    exact retained_law n m hp hq hb hd
  · intro n m
    rw [← Measure.map_map ((measurable_addBlocks v w).prodMap measurable_id) (measurable_decode P),
      weighted_decode P hv hw n m hp hq hb hd]
    exact joint_law v w n m hp hq hb hd
  · intro F hF
    have hc : c ≠ 0 := by
      intro h
      simpa [h] using P.constant_c
    simp_rw [weighted_eq P hv hw _ _ hp hq hb hd]
    exact full_limit v w hv hw c hc hp hq hb hd hN hM F hF

end
end DiskDet.TwoCharge
