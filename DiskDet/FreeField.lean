import DiskDet.DiskFields
import DiskDet.SobolevRecovery
import DiskDet.HarmonicCovariance

/-! # Independent Gaussian components of the centered disk law

On the product of two standard Gaussian sequence spaces the two terms
are a zero-boundary field in the Dirichlet dual and a harmonic field
represented by a locally uniformly convergent series. The harmonic
term is also the observation of the planar L² limit. Their sum has
the centered law used for the disk weight at unit charges.
-/

open Filter MeasureTheory ProbabilityTheory Topology InnerProductSpace
open scoped RealInnerProductSpace
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000

noncomputable section
namespace DiskDet.Sobolev
open HarmonicMass

local notation "Pstd" => Loops.coordinateLaw 1
local instance prob_std : IsProbabilityMeasure Pstd := by
  unfold Loops.coordinateLaw
  infer_instance

/-- The random harmonic component in the negative Sobolev space. -/
def harmonicDistribution (x : ℕ → ℝ) : H0 := observe (planeGaussian x)

theorem measurable_harmonicDistribution : Measurable harmonicDistribution :=
  (observe.continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable planeGaussian)).measurable

theorem represents_observe {u : Plain} {f : ℂ → ℝ}
    (hu : (u : ℂ → ℝ) =ᵐ[volume] D.indicator f) : Represents (observe u) f := by
  intro t
  change ⟪into t, observe u⟫ = _
  rw [real_inner_comm, pairing, L2.inner_def, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [hu, values_ae t] with z hz ht
  rw [hz, ht]
  by_cases h : z ∈ D <;> simp [h, RCLike.inner_apply, mul_comm]

/-- A single conull set gives equality against every compact smooth test. -/
theorem harmonic_represents :
    ∀ᵐ x ∂Pstd, Represents (harmonicDistribution x) (field x) ∧
      HarmonicOnNhd (field x) D ∧ field x 0 = 0 := by
  filter_upwards [gaussian_field_ae] with x hx
  exact ⟨represents_observe hx.2.2.2, hx.2.1, field_zero x⟩

theorem harmonicDistribution_ae :
    harmonicDistribution =ᵐ[Pstd] Readout.field id harmonicImage := by
  filter_upwards [gaussian_field_ae] with x hx
  have he := hx.2.2.1.mapL observe
  simp only [map_smul] at he
  exact he.tendsto_sum_nat.limUnder_eq.symm

/-- On one common event all point values are recovered from the distribution. -/
theorem harmonic_path_ae :
    (fun x (z : D) => pointValue z (harmonicDistribution x)) =ᵐ[Pstd]
      (fun x (z : D) => field x z) := by
  filter_upwards [harmonic_represents] with x hx
  funext z
  exact pointValue_eq hx.1 (fun y hy =>
    (hx.2.1 y hy).1.continuousAt.continuousWithinAt) z

theorem harmonic_path_measurable :
    AEMeasurable (fun x (z : D) => field x z) Pstd := by
  have h : Measurable (fun x (z : D) => pointValue z (harmonicDistribution x)) :=
    measurable_pi_lambda _ fun z =>
      (measurable_pointValue z).comp measurable_harmonicDistribution
  exact h.aemeasurable.congr harmonic_path_ae

/-- Two independent standard Gaussian sequences, on the same space as
the two random fields in the decomposition. -/
abbrev FreeSample := (ℕ → ℝ) × (ℕ → ℝ)

def freeSource : Measure FreeSample := (Pstd).prod Pstd

instance freeSource_probability : IsProbabilityMeasure freeSource := by
  unfold freeSource
  infer_instance

/-- The first sequence gives the zero-boundary field. -/
def freeBulk (B : SmoothBasis) (ω : FreeSample) : H0 := Readout.field id (bulk B.e) ω.1

/-- The second sequence gives the random harmonic distribution. -/
def freeHarmonic (ω : FreeSample) : H0 := harmonicDistribution ω.2

/-- Its harmonic representative, specified on the disk. -/
def freeValues (ω : FreeSample) (z : D) : ℝ := field ω.2 z

variable (B : SmoothBasis)

theorem freeBulk_law : MeasurePreserving (freeBulk B) freeSource (gaussianLaw B.e).toMeasure := by
  have h : MeasurePreserving (Readout.field id (bulk B.e)) Pstd (gaussianLaw B.e).toMeasure := by
    refine ⟨Readout.measurable_field _ _, ?_⟩
    change (Pstd).map _ = (SequenceLaw.source 1).map _
    rw [TwoCharge.standard_source]
  exact h.comp measurePreserving_fst

theorem measurable_freeHarmonic : Measurable freeHarmonic :=
  measurable_harmonicDistribution.comp measurable_snd

theorem independent_components : IndepFun (freeBulk B) freeHarmonic freeSource :=
  indepFun_prod (Readout.measurable_field id (bulk B.e)) measurable_harmonicDistribution

theorem independent_path : IndepFun (freeBulk B) freeValues freeSource :=
  indepFun_prod₀ (Readout.measurable_field id (bulk B.e)).aemeasurable harmonic_path_measurable

theorem freeHarmonic_represents :
    ∀ᵐ ω ∂freeSource, Represents (freeHarmonic ω) (field ω.2) ∧
      HarmonicOnNhd (field ω.2) D ∧ field ω.2 0 = 0 :=
  Measure.quasiMeasurePreserving_snd.ae harmonic_represents

theorem freeHarmonic_weak : ∀ᵐ ω ∂freeSource, WeakHarmonic (freeHarmonic ω) :=
  freeHarmonic_represents.mono fun _ h => h.1.weakHarmonic h.2.1

/-- The sum of these independent fields has the existing centered law. -/
theorem sum_centeredLaw :
    MeasurePreserving (fun ω => freeBulk B ω + freeHarmonic ω)
      freeSource (centeredLaw B 1 1).toMeasure := by
  refine ⟨(freeBulk_law B).measurable.add measurable_freeHarmonic, ?_⟩
  rw [centeredLaw, TwoCharge.centered_eq, TwoCharge.standard_source]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae harmonicDistribution_ae] with ω hω
  exact congrArg (freeBulk B ω + ·) hω

private theorem second_standard :
    MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
  measurePreserving_snd

/-- The actual point process on the coupled sample space has the
logarithmic covariance, also at coincident interior points. -/
theorem free_covariance (z w : D) :
    covariance (fun ω => freeValues ω z) (fun ω => freeValues ω w) freeSource =
      HarmonicKernel.K z w := by
  have hz := mem_ball_zero_iff.mp z.property
  have hw := mem_ball_zero_iff.mp w.property
  have hm (u : D) : AEStronglyMeasurable (fun x => field x u)
      (freeSource.map (@Prod.snd (ℕ → ℝ) (ℕ → ℝ))) := by
    rw [second_standard.map_eq]
    exact (point_memLp (mem_ball_zero_iff.mp u.property)).1
  unfold freeValues
  rw [← covariance_map_fun (hm z) (hm w) second_standard.aemeasurable, second_standard.map_eq]
  exact field_covariance hz hw

/-- Every finite real linear combination is centered Gaussian. -/
theorem free_linear_gaussian {ι : Type*} (s : Finset ι) (c : ι → ℝ) (z : ι → D) :
    freeSource.map (fun ω => ∑ i ∈ s, c i * freeValues ω (z i)) =
      gaussianReal 0
        (∑ i ∈ s, ∑ k ∈ s, c i * c k * HarmonicKernel.K (z i) (z k)).toNNReal := by
  let f (x : ℕ → ℝ) := ∑ i ∈ s, c i * field x (z i)
  have hm : AEMeasurable f (freeSource.map (@Prod.snd (ℕ → ℝ) (ℕ → ℝ))) := by
    rw [second_standard.map_eq]
    apply Finset.aemeasurable_fun_sum
    intro i _
    exact aemeasurable_const.mul (point_memLp (mem_ball_zero_iff.mp (z i).property)).aemeasurable
  change freeSource.map (f ∘ Prod.snd) = _
  rw [← hm.map_map_of_aemeasurable second_standard.aemeasurable, second_standard.map_eq]
  exact field_linear_gaussian s c (fun i => (z i).val)
    (fun i _ => mem_ball_zero_iff.mp (z i).property)

/-- The same independent pair is recovered from the sum under the
coupling. The second equality holds simultaneously at every point. -/
theorem free_recovered :
    ∀ᵐ ω ∂freeSource,
      extractHarmonic B.e (freeBulk B ω + freeHarmonic ω) = freeHarmonic ω ∧
      extractValues B.e (freeBulk B ω + freeHarmonic ω) = freeValues ω := by
  have hr := (projection_recovery B.e B.ortho 1 (freeBulk_law B)
    freeHarmonic_weak).2.2.2.2
  filter_upwards [hr, second_standard.quasiMeasurePreserving.ae harmonic_path_ae] with ω hω hp
  rw [one_smul] at hω
  refine ⟨hω, ?_⟩
  funext z
  rw [extractValues, hω]
  exact congrFun hp z

/-- The pair reconstructed on the centered law itself has a product
distribution. This also states independence without the auxiliary
Gaussian sequence sample space. -/
theorem recovered_product_law :
    (centeredLaw B 1 1).toMeasure.map
      (fun y => (y - extractHarmonic B.e y, extractHarmonic B.e y)) =
      (gaussianLaw B.e).toMeasure.prod ((Pstd).map harmonicDistribution) := by
  have hm : Measurable (fun y => (y - extractHarmonic B.e y, extractHarmonic B.e y)) :=
    (measurable_id.sub (measurable_extractHarmonic _)).prodMk (measurable_extractHarmonic _)
  have hbulk : (gaussianLaw B.e).toMeasure = (Pstd).map (Readout.field id (bulk B.e)) := by
    change (SequenceLaw.source 1).map _ = _
    rw [TwoCharge.standard_source]
  rw [← (sum_centeredLaw B).map_eq, Measure.map_map hm (sum_centeredLaw B).measurable,
    hbulk, Measure.map_prod_map _ _ (Readout.measurable_field _ _) measurable_harmonicDistribution]
  apply Measure.map_congr
  filter_upwards [free_recovered B] with ω hω
  simp only [Function.comp_apply, hω.1, add_sub_cancel_right]
  rfl

/-- The split, harmonicity, pinning and covariance for the centered
series law. The only parameter is a smooth complete Dirichlet basis. -/
theorem free_field_split :
    MeasurePreserving (freeBulk B) freeSource (gaussianLaw B.e).toMeasure ∧
    MeasurePreserving (fun ω => freeBulk B ω + freeHarmonic ω)
      freeSource (centeredLaw B 1 1).toMeasure ∧
    IndepFun (freeBulk B) freeHarmonic freeSource ∧
    IndepFun (freeBulk B) freeValues freeSource ∧
    (∀ᵐ ω ∂freeSource, Represents (freeHarmonic ω) (field ω.2) ∧
      HarmonicOnNhd (field ω.2) D ∧ field ω.2 0 = 0) ∧
    (∀ z w : D, covariance (fun ω => freeValues ω z) (fun ω => freeValues ω w)
      freeSource = HarmonicKernel.K z w) ∧
    (∀ (n : ℕ) (c : Fin n → ℝ) (z : Fin n → D),
      freeSource.map (fun ω => ∑ i, c i * freeValues ω (z i)) =
        gaussianReal 0
          (∑ i, ∑ k, c i * c k * HarmonicKernel.K (z i) (z k)).toNNReal) :=
  ⟨freeBulk_law B, sum_centeredLaw B, independent_components B, independent_path B,
    freeHarmonic_represents, free_covariance, fun _ c z => free_linear_gaussian _ c z⟩

end DiskDet.Sobolev
