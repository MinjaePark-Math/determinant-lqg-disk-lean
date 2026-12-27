import DiskDet.DiskAutomorphism
import Mathlib.Analysis.Complex.Schwarz

/-! # Every biholomorphic self-map of the open disk is a Chart -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart

theorem differentiableOn (c : Chart) : DifferentiableOn ℂ c.act D :=
  fun _ hz => (c.hol (mem_ball_zero_iff.mp hz).le).differentiableWithinAt

theorem mapsTo (c : Chart) : MapsTo c.act D D := fun _ => c.interior

theorem rotation {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hg : DifferentiableOn ℂ g D)
    (mf : MapsTo f D D) (mg : MapsTo g D D) (hl : LeftInvOn g f D)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ EqOn f (fun z => u * z) D := by
  let z : ℂ := 1 / 2
  have hz : z ∈ D := by rw [mem_ball_zero_iff]; norm_num [z,norm_div]
  have hn : z ≠ 0 := by norm_num [z]
  have he : ‖f z‖ = ‖z‖ := by
    refine le_antisymm (norm_le_norm_of_mapsTo_ball_self hf mf hf0
      (mem_ball_zero_iff.mp hz)) ?_
    have h := norm_le_norm_of_mapsTo_ball_self hg mg hg0 (mem_ball_zero_iff.mp (mf hz))
    rwa [hl hz] at h
  have hs : ‖dslope f 0 z‖ = 1 / 1 := by
    rw [dslope_of_ne _ hn,slope_def_module,sub_zero,hf0,sub_zero,norm_smul,norm_inv,
        he,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn),one_div,inv_one]
  have ha := affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div hf
    (show MapsTo f D (ball (f 0) 1) by rw [hf0]; exact mf) hz hs
  refine ⟨dslope f 0 z, by simpa using hs,fun w hw => ?_⟩
  simpa only [hf0,zero_add,sub_zero,smul_eq_mul,mul_comm w] using ha hw

theorem classify {ψ χ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ D) (hχ : DifferentiableOn ℂ χ D)
    (mψ : MapsTo ψ D D) (mχ : MapsTo χ D D)
    (hl : LeftInvOn χ ψ D) (hr : LeftInvOn ψ χ D) :
    ∃ c : Chart, EqOn ψ c.act D ∧ EqOn χ c.inv.act D := by
  have h0 : (0 : ℂ) ∈ D := mem_ball_self (by norm_num)
  let d : Chart := ⟨1,χ 0,norm_one,mem_ball_zero_iff.mp (mχ h0)⟩
  have hdz : d.act (χ 0) = 0 := by simp [d,act,automorphism]
  have hdi : d.inv.act 0 = χ 0 := by
    simpa only [hdz] using d.left (mχ h0)
  let f := ψ ∘ d.inv.act
  let g := d.act ∘ χ
  have hf : DifferentiableOn ℂ f D := hψ.comp d.inv.differentiableOn d.inv.mapsTo
  have hg : DifferentiableOn ℂ g D := d.differentiableOn.comp hχ mχ
  have hfg : LeftInvOn g f D := by
    intro z hz
    simp only [f,g,Function.comp_apply,hl (d.inv.interior hz),d.right hz]
  obtain ⟨u,hu,he⟩ := rotation hf hg (mψ.comp d.inv.mapsTo) (d.mapsTo.comp mχ) hfg
    (by rw [show f 0 = ψ (d.inv.act 0) from rfl,hdi,hr h0]) hdz
  let c : Chart := ⟨u,χ 0,hu,mem_ball_zero_iff.mp (mχ h0)⟩
  have hc : EqOn ψ c.act D := by
    intro z hz
    have h := he (d.interior hz)
    change ψ (d.inv.act (d.act z)) = u * d.act z at h
    rw [d.left hz] at h
    simpa only [c,d,act,automorphism,one_mul] using h
  refine ⟨c,hc,fun z hz => ?_⟩
  rw [← c.left (mχ hz),← hc (mχ hz),hr hz]

end Chart
end DiskDet.Sobolev

