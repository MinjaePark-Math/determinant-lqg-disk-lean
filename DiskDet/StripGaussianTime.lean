import DiskDet.StripCovariance
import DiskDet.SemicircleFirstChaos

/-! The actual semicircle process in logarithmic time. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev Semicircle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

def LinearNoise (X : FreeSample → ℝ) : Prop :=
  ∃ U V : H, U ∈ firstChaos ∧ V ∈ firstChaos ∧
    X =ᵐ[freeSource] fun x => U x.1 + V x.2

variable {X Y : FreeSample → ℝ}
private theorem hp : MeasurePreserving (@Prod.fst (ℕ → ℝ) (ℕ → ℝ))
    freeSource Pstd := measurePreserving_fst
private theorem hq : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ))
    freeSource Pstd := measurePreserving_snd

theorem LinearNoise.sub (h : LinearNoise X) (g : LinearNoise Y) : LinearNoise (X - Y) := by
  obtain ⟨U,V,hU,hV,hx⟩ := h
  obtain ⟨S,T,hS,hT,hy⟩ := g
  refine ⟨U-S,V-T,firstChaos.sub_mem hU hS,firstChaos.sub_mem hV hT,?_⟩
  filter_upwards [hx,hy,hp.quasiMeasurePreserving.ae (Lp.coeFn_sub U S),
    hq.quasiMeasurePreserving.ae (Lp.coeFn_sub V T)] with x hx hy h g
  rw [Pi.sub_apply,hx,hy,h,g,Pi.sub_apply,Pi.sub_apply]
  ring

theorem LinearNoise.add (h : LinearNoise X) (g : LinearNoise Y) : LinearNoise (X + Y) := by
  obtain ⟨U,V,hU,hV,hx⟩ := h
  obtain ⟨S,T,hS,hT,hy⟩ := g
  refine ⟨U+S,V+T,firstChaos.add_mem hU hS,firstChaos.add_mem hV hT,?_⟩
  filter_upwards [hx,hy,hp.quasiMeasurePreserving.ae (Lp.coeFn_add U S),
    hq.quasiMeasurePreserving.ae (Lp.coeFn_add V T)] with x hx hy h g
  rw [Pi.add_apply,hx,hy,h,g,Pi.add_apply,Pi.add_apply]
  ring

theorem LinearNoise.smul (h : LinearNoise X) (c : ℝ) : LinearNoise (c • X) := by
  obtain ⟨U,V,hU,hV,hx⟩ := h
  refine ⟨c • U,c • V,firstChaos.smul_mem c hU,firstChaos.smul_mem c hV,?_⟩
  filter_upwards [hx,hp.quasiMeasurePreserving.ae (Lp.coeFn_smul c U),
    hq.quasiMeasurePreserving.ae (Lp.coeFn_smul c V)] with x hx h g
  rw [Pi.smul_apply,hx,h,g,Pi.smul_apply,Pi.smul_apply,smul_add]

theorem LinearNoise.sum {ι : Type*} (s : Finset ι) (X : ι → FreeSample → ℝ)
    (h : ∀ i, LinearNoise (X i)) : LinearNoise (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨0,0,firstChaos.zero_mem,firstChaos.zero_mem,?_⟩
    filter_upwards [hp.quasiMeasurePreserving.ae (Lp.coeFn_zero ℝ 2 Pstd),
      hq.quasiMeasurePreserving.ae (Lp.coeFn_zero ℝ 2 Pstd)] with x hx hy
    rw [hx,hy,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,add_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem LinearNoise.gaussian (h : LinearNoise X) :
    freeSource.map X = gaussianReal 0 (variance X freeSource).toNNReal := by
  obtain ⟨U,V,hU,hV,hx⟩ := h
  let v := (‖U‖^2).toNNReal + (‖V‖^2).toNNReal
  have hm : AEMeasurable X freeSource :=
    (((Lp.memLp U).comp_measurePreserving hp).add
      ((Lp.memLp V).comp_measurePreserving hq)).aemeasurable.congr hx.symm
  have he : freeSource.map X = gaussianReal 0 v :=
    (Measure.map_congr hx).trans (coupled_gaussian (first_gaussian hU) (first_gaussian hV))
  have hv : variance X freeSource = (v:ℝ) := by
    have hd : IdentDistrib X id freeSource (gaussianReal 0 v) :=
      ⟨hm,measurable_id.aemeasurable,by rw [Measure.map_id,he]⟩
    exact hd.variance_eq.trans variance_id_gaussianReal
  rw [hv,Real.toNNReal_coe]
  exact he

def meanAt (A : SmoothBasis) (t : ℝ) := fullMean A 0 (exp t)
def radial (A : SmoothBasis) (t : ℝ) := meanAt A t - meanAt A 0

theorem mean_linear (A : SmoothBasis) (t : ℝ) : LinearNoise (meanAt A t) :=
  ⟨bulkVector A 0 (exp t),meanVector 0 (exp t),series_first _,
    gaussianSpace_first (mean_mem 0 (exp_pos _)),EventuallyEq.rfl⟩

theorem radial_linear (A : SmoothBasis) (t : ℝ) : LinearNoise (radial A t) :=
  (mean_linear A t).sub (mean_linear A 0)

theorem finite_gaussian_radial (A : SmoothBasis) {ι : Type*} (s : Finset ι) (c t : ι → ℝ) :
    freeSource.map (∑ i ∈ s, c i • radial A (t i)) =
      gaussianReal 0 (variance (∑ i ∈ s, c i • radial A (t i)) freeSource).toNNReal :=
  (LinearNoise.sum _ _ (fun i => (radial_linear A (t i)).smul (c i))).gaussian

end DiskDet.DiameterGreen
