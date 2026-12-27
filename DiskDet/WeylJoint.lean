import DiskDet.CircleProcessLaw
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas

/-! # Joint continuity of the change of local field

For a convergent sequence of fields, the sets of group elements for
which a whole tail lies in an open set are Borel. Replace them by open
sets off a common meagre set. A single right factor moves the varying
group elements and their limit off this set. It can be removed using
continuity for the fixed inverse.
-/
open Filter Set Topology TopologicalSpace
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart Sobolev
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

private def shiftHomeo (t g : Triple) : Triple ≃ₜ Triple where
  toFun := act t g
  invFun := act g t
  left_inv := act_inv t g
  right_inv := act_inv g t
  continuous_toFun := continuous_act continuous_const continuous_const continuous_id
  continuous_invFun := continuous_act continuous_const continuous_const continuous_id

theorem joint_weyl (t : Triple) : Continuous (weyl t) := by
  letI := localCompact
  letI : Nonempty Triple := ⟨t⟩
  apply continuous_iff_seqContinuous.mpr
  intro z p hz
  let E := fun (U : countableBasis LocalDual) (N : ℕ) =>
    {h : Triple | ∀ n ≥ N, change t (z n).1 h ∈ U.val}
  have hm (U : countableBasis LocalDual) (N : ℕ) : MeasurableSet (E U N) := by
    simp only [E,setOf_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      ((weyl_meas t).comp (measurable_const.prodMk measurable_id))
        (isOpen_of_mem_countableBasis U.property).measurableSet
  choose O ho he using fun U N => (hm U N).residualEq_isOpen
  let Good := fun h => ∀ U N, h ∈ E U N ↔ h ∈ O U N
  have hg : ∀ᶠ h in residual Triple, Good h :=
    eventually_countable_forall.mpr fun U => eventually_countable_forall.mpr fun N =>
      (he U N).mem_iff
  have hv (g : Triple) : ∀ᶠ k in residual Triple, Good (act t g k) :=
    (tendsto_residual_of_isOpenMap (shiftHomeo t g).continuous
      (shiftHomeo t g).isOpenMap).eventually hg
  have hall : ∀ᶠ k in residual Triple, ∀ n, Good (act t (z n).2 k) :=
    eventually_countable_forall.mpr fun n => hv _
  obtain ⟨k,hk,hkn⟩ := (dense_of_mem_residual ((hv p.2).and hall)).nonempty
  have ht : Tendsto (fun n => act t (z n).2 k) atTop (𝓝 (act t p.2 k)) :=
    (continuous_act continuous_const continuous_snd continuous_const).continuousAt.tendsto.comp hz
  have hd : Tendsto (fun n => change t (z n).1 (act t (z n).2 k)) atTop
      (𝓝 (change t p.1 (act t p.2 k))) := by
    apply tendsto_def.mpr
    intro s hs
    obtain ⟨u,hu,hm',hus⟩ := (isBasis_countableBasis _).mem_nhds_iff.mp hs
    let U : countableBasis LocalDual := ⟨u,hu⟩
    have ha : Tendsto (fun n => change t (z n).1 (act t p.2 k)) atTop
        (𝓝 (change t p.1 (act t p.2 k))) :=
      (weyl_cont t _).continuousAt.tendsto.comp hz.fst_nhds
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ha.eventually
      ((isOpen_of_mem_countableBasis hu).eventually_mem hm'))
    have hb := ht.eventually ((ho U N).eventually_mem ((hk U N).1 hN))
    filter_upwards [hb,eventually_ge_atTop N] with n hn hn'
    exact hus (((hkn n U N).2 hn) n hn')
  simp_rw [← change_comp] at hd
  have hh : Tendsto (fun n => change t (change t (change t (z n).1 (z n).2) k) (pre t t k))
      atTop (𝓝 (change t (change t (change t p.1 p.2) k) (pre t t k))) :=
    (weyl_cont t _).continuousAt.tendsto.comp hd
  simp_rw [change_inv] at hh
  exact hh

end DiskDet.TripleAction
