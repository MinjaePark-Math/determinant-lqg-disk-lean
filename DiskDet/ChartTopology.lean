import DiskDet.WeylAction
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # The disk group with its ordinary parameter topology -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

open UniformEmbedding
namespace Chart

def parameters : Chart ≃ Boundary × D where
  toFun b := (⟨b.u,b.hu⟩,⟨b.a,mem_ball_zero_iff.mpr b.ha⟩)
  invFun z := ⟨z.1,z.2,z.1.property,mem_ball_zero_iff.mp z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : TopologicalSpace Chart := TopologicalSpace.induced parameters inferInstance

def paramHomeo : Chart ≃ₜ Boundary × D where
  toEquiv := parameters
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (by
    change Continuous (parameters ∘ parameters.symm)
    simpa using (continuous_id : Continuous (id : Boundary × D → _)))

instance : MeasurableSpace Chart := borel Chart
instance : BorelSpace Chart := ⟨rfl⟩
instance : T2Space Chart := paramHomeo.isEmbedding.t2Space
local instance : SecondCountableTopology Boundary :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

instance : SecondCountableTopology Chart := paramHomeo.isEmbedding.secondCountableTopology

instance compact_circle : CompactSpace Boundary := by
  have h : {z : ℂ | ‖z‖ = 1} = sphere (0 : ℂ) 1 := by
    ext z
    simp
  apply isCompact_iff_compactSpace.mp
  change IsCompact {z : ℂ | ‖z‖ = 1}
  rw [h]
  exact isCompact_sphere _ _

instance localDisk : LocallyCompactSpace D := isOpen_ball.locallyCompactSpace
instance : LocallyCompactSpace Chart := paramHomeo.isOpenEmbedding.locallyCompactSpace

@[fun_prop] theorem cont_u : Continuous Chart.u :=
  continuous_subtype_val.comp (continuous_fst.comp paramHomeo.continuous)

@[fun_prop] theorem cont_a : Continuous Chart.a :=
  continuous_subtype_val.comp (continuous_snd.comp paramHomeo.continuous)

theorem continuous_of_pair {X : Type*} [TopologicalSpace X] {f : X → Chart}
    (hu : Continuous fun x => (f x).u) (ha : Continuous fun x => (f x).a) :
    Continuous f :=
  continuous_induced_rng.mpr ((hu.subtype_mk _).prodMk (ha.subtype_mk _))

instance : ContinuousInv Chart where
  continuous_inv := continuous_of_pair (by change Continuous fun c : Chart => conj c.u; fun_prop)
    (by change Continuous fun c : Chart => -c.u * c.a; fun_prop)

theorem cont_act {X : Type*} [TopologicalSpace X] {b : X → Chart} {f : X → ℂ}
    (hb : Continuous b) (hf : Continuous f) (hd : ∀ x, ‖f x‖ ≤ 1) :
    Continuous (fun x => (b x).act (f x)) :=
  (cont_u.comp hb).mul ((hf.sub (cont_a.comp hb)).div
    (continuous_const.sub ((Complex.continuous_conj.comp (cont_a.comp hb)).mul hf))
    fun x => (b x).denom (hd x))

theorem cont_mark : Continuous mark :=
  (cont_act (b := id) (f := fun _ => 1) continuous_id continuous_const
    (by simp)).subtype_mk _

theorem cont_move (b : Chart) : Continuous b.move :=
  (cont_act (b := fun _ => b.inv) (f := fun x : Boundary => x.val) continuous_const
    continuous_subtype_val (fun x => x.property.le)).subtype_mk _

@[fun_prop] theorem measurable_act : Measurable (Function.uncurry Chart.act) := by
  have hu := cont_u.measurable
  have ha := cont_a.measurable
  unfold Function.uncurry act automorphism
  fun_prop

end Chart
end DiskDet.Sobolev

