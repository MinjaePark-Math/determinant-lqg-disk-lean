import DiskDet.CriticalReadout
import DiskDet.DiskPerimeter

/-! # Stability of a split local field under weak convergence

The Gaussian part lives in H⁻¹. The other coordinates can be observed
in a weaker topology, provided the individual test probes are continuous.
The harmonic part may be dependent on the record. -/
open Filter MeasureTheory Topology Set TopologicalSpace
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1100000
namespace DiskDet.Sobolev
noncomputable section
open SequenceLaw Readout
namespace NearCritical

variable {E A ι : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [Module ℝ E] [TopologicalSpace A]
    {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
variable (B : SmoothBasis) (L : H0 →L[ℝ] E) (probe : Test → E →L[ℝ] ℝ)

def combine (z : H0 × E × A) : E × A := (L z.1 + z.2.1,z.2.2)
def subtract (z : H0 × E × A) : H0 × E × A := (z.1,z.2.1 - L z.1,z.2.2)
def code (z : E × A) : ℕ → ℝ := fun j => probe (B.e j) z.1
def split (z : E × A) := subtract L (recoverPair B (code B probe) z)

theorem continuous_combine : Continuous (combine (A := A) L) := by unfold combine; fun_prop

theorem continuous_subtract : Continuous (subtract (A := A) L) := by unfold subtract; fun_prop
omit [IsTopologicalAddGroup E] in
theorem continuous_code : Continuous (code (A := A) B probe) := by unfold code; fun_prop

def harmonicSet := {x : E | ∀ t, probe t x = 0}

omit [IsTopologicalAddGroup E] in
theorem closed_set : IsClosed (harmonicSet probe) := by
  simp only [harmonicSet,setOf_forall]
  exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const

variable [MetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [MetrizableSpace A]
    [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]

omit [MetrizableSpace E] [MetrizableSpace A] in
theorem measurable_split : Measurable (split (A := A) B L probe) :=
  (continuous_subtract L).measurable.comp (measurable_recoverPair B (continuous_code B probe))

def combined (ρ : ProbabilityMeasure (E × A)) :=
  ((gaussianLaw B.e).prod ρ).map (continuous_combine L).measurable.aemeasurable

variable {L probe} (compat : ∀ t g, probe t (L g) = coefficient t g)

omit [MetrizableSpace E] [MetrizableSpace A] in
include compat in
theorem recover_joint {ρ : ProbabilityMeasure (E × A)}
    (hρ : ∀ᵐ z ∂ρ.toMeasure, z.1 ∈ harmonicSet probe) :
    (combined B L ρ).toMeasure.map (code B probe) = source 1 ∧
    (combined B L ρ).toMeasure.map (split B L probe) =
      (gaussianLaw B.e).toMeasure.prod ρ.toMeasure := by
  let V := field id (bulk B.e)
  let J := Prod.map V (id : E × A → E × A)
  have hV : Measurable V := measurable_field _ _
  have hJ : Measurable J := hV.prodMap measurable_id
  have hc := (continuous_combine (A := A) L).measurable
  have hp := Measure.map_prod_map (source 1) ρ.toMeasure hV measurable_id
  rw [Measure.map_id] at hp
  have he : (gaussianLaw B.e).toMeasure.prod ρ.toMeasure =
      ((source 1).prod ρ.toMeasure).map J := hp
  have hr : ∀ᵐ x ∂source 1, coords B.e (V x) = x :=
    FixedBoundary.recover_bulk _ (bulk_summable _ B.ortho) (fun i => coefficient (B.e i))
      (probes _ B.ortho).bulk_v (by norm_num)
  have hx : code B probe ∘ (combine L ∘ J) =ᵐ[(source 1).prod ρ.toMeasure] Prod.fst := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr,
      Measure.quasiMeasurePreserving_snd.ae hρ] with z hz hh
    funext i
    change probe (B.e i) (L (V z.1) + z.2.1) = z.1 i
    rw [map_add,compat,hh (B.e i),add_zero]
    exact congrFun hz i
  rw [combined,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    he, Measure.map_map hc hJ,Measure.map_map (continuous_code _ _).measurable (hc.comp hJ),
    Measure.map_map (measurable_split _ _ _) (hc.comp hJ),Measure.map_congr hx,
    Measure.map_fst_prod,measure_univ,one_smul]
  refine ⟨rfl,Measure.map_congr ?_⟩
  filter_upwards [hx] with z hz
  change code B probe (combine L (J z)) = z.1 at hz
  change subtract L (V (code B probe (combine L (J z))),combine L (J z)) = J z
  rw [hz]
  simp only [subtract,combine,J,Prod.map,add_sub_cancel_left,id_eq]

include compat in
/-- Once the near-critical field and boundary record converge in one chart,
the harmonic remainders converge and the critical limit splits independently.
There is no extra tightness or compactness premise. -/
theorem joint_split {ρ : ι → ProbabilityMeasure (E × A)}
    {μ : ProbabilityMeasure (E × A)}
    (hs : ∀ i, ∀ᵐ z ∂(ρ i).toMeasure, z.1 ∈ harmonicSet probe)
    (h : Tendsto (fun i => combined B L (ρ i)) l (𝓝 μ)) :
    ∃ ν : ProbabilityMeasure (E × A),
      (∀ᵐ z ∂ν.toMeasure, z.1 ∈ harmonicSet probe) ∧
      μ.toMeasure.map (split B L probe) = (gaussianLaw B.e).toMeasure.prod ν.toMeasure ∧
      μ = combined B L ν ∧ Tendsto ρ l (𝓝 ν) ∧
      Tendsto (fun i => (gaussianLaw B.e).prod (ρ i)) l (𝓝 ((gaussianLaw B.e).prod ν)) := by
  have hid := fun i => recover_joint B compat (hs i)
  have hr := (recover_limit B (continuous_code B probe) h (fun i => (hid i).1)).2
  let J := μ.map (measurable_split B L probe).aemeasurable
  have ht : Tendsto (fun i => (gaussianLaw B.e).prod (ρ i)) l (𝓝 J) := by
    have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hr (continuous_subtract L)
    have he (θ : ProbabilityMeasure (E × A)) :
        (θ.map (measurable_recoverPair B (continuous_code B probe)).aemeasurable).map
          (continuous_subtract L).measurable.aemeasurable =
        θ.map (measurable_split B L probe).aemeasurable := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map (continuous_subtract L).measurable (measurable_recoverPair B (continuous_code B probe))]
      rfl
    simp_rw [he] at hm
    apply hm.congr'
    exact Eventually.of_forall fun i => ProbabilityMeasure.toMeasure_injective (hid i).2
  let ν := J.map measurable_snd.aemeasurable
  have hν : Tendsto ρ l (𝓝 ν) := by
    apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht continuous_snd).congr'
    refine Eventually.of_forall fun i => ProbabilityMeasure.toMeasure_injective ?_
    simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
      Measure.map_snd_prod,measure_univ,one_smul]
  have hp : Tendsto (fun i => (gaussianLaw B.e).prod (ρ i)) l
      (𝓝 ((gaussianLaw B.e).prod ν)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := gaussianLaw B.e)).prodMk_nhds hν)
  refine ⟨ν,?_,congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique ht hp),?_,hν,hp⟩
  · have ho := (closed_set probe).isOpen_compl.preimage
      (continuous_fst : Continuous (Prod.fst : E × A → E))
    have hn (i : ι) : (ρ i).toMeasure (Prod.fst ⁻¹' (harmonicSet probe)ᶜ) = 0 := hs i
    have hh := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν ho
    change ν.toMeasure (Prod.fst ⁻¹' (harmonicSet probe)ᶜ) = 0
    simpa only [hn,liminf_const,nonpos_iff_eq_zero] using hh
  · exact tendsto_nhds_unique h
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp (continuous_combine L))

end NearCritical

end
end DiskDet.Sobolev
