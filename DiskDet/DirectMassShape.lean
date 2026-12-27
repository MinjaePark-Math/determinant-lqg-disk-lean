import DiskDet.WallChangeLipschitz

/-! ## WallChangeAmplitude -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {j : ℝ}

def phaseFraction (P : ℝ) := P/(1+P)

theorem fraction_norm (hp : 0 ≤ p) : ‖phaseFraction p‖ ≤ 1 := by
  rw [phaseFraction,Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  linarith

theorem fraction_ratio (hp : 0 ≤ p) (m : ℝ) :
    (1+p)*(1-phaseFraction p-m*phaseFraction p) = 1-m*p := by
  have he : 0 < 1+p := by positivity
  unfold phaseFraction
  field_simp
  ring

abbrev RimPoint := ℝ × ℂ × ℂ × ℝ

def pathRoot (q : ℂ → ℝ) (u : ℝ) := metricRoot (line flat q u)

def rimWidth (q : ℂ → ℝ) (v : RimPoint) :=
  pathRoot q v.1 v.2.1 * pathRoot q v.1 v.2.2.1

def rimAmplitude (q : ℂ → ℝ) (v : RimPoint) :=
  q v.2.2.1 * pathRoot q v.1 v.2.2.1 ^ 2 * rimSpeed (pathRoot q v.1) v.2.2.1 v.2.1 *
    (1-v.2.2.2-rimWidth q v*v.2.2.2)

theorem rim_positive (q : ℂ → ℝ) (v : RimPoint) : 0 < rimWidth q v :=
  mul_pos (metricRoot_pos _ _) (metricRoot_pos _ _)

include hq in
theorem rim_gaussian :
    ∃ K L, GaussianData (rimAmplitude q) (rimWidth q) 1 K L := by
  have h : ContDiff ℝ ∞ (Function.uncurry (pathRoot q)) :=
    optical_path hq (σ := flat) contDiff_const
  have h1 : ContDiff ℝ ∞ (fun v : RimPoint => v.1) := contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun v : RimPoint => v.2.1) := contDiff_snd.fst
  have h3 : ContDiff ℝ ∞ (fun v : RimPoint => v.2.2.1) := contDiff_snd.snd.fst
  have h4 : ContDiff ℝ ∞ (fun v : RimPoint => v.2.2.2) := contDiff_snd.snd.snd
  have hx := h.comp (h1.prodMk h2)
  have hy := h.comp (h1.prodMk h3)
  have hd := (family_derivative (W := pathRoot q) h).comp (h1.prodMk h2)
  have he : ContDiff ℝ ∞ (rimWidth q) := hx.mul hy
  refine gaussian_data ?_ he (rim_positive q) zero_le_one
  have hc := (contDiff_const (𝕜 := ℝ) (c := (1:ℝ)) |>.sub h4).sub (he.mul h4)
  exact (((hq.comp h3).mul (hy.pow 2)).mul
    (hy.mul (hx.add (hd.clm_apply h2)))).mul hc

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WallChangeGeometry -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {j : ℝ}

theorem radial_near (hy : y ∈ D) : ‖y-‖y‖⁻¹ • y‖ ≤ slack y := by
  by_cases h : y = 0
  · simp [h,slack]
  have hp := norm_pos_iff.mpr h
  have he : y-‖y‖⁻¹ • y = (‖y‖-1) • (‖y‖⁻¹ • y) := by
    rw [sub_smul,one_smul,smul_inv_smul₀ hp.ne']
  rw [D,mem_ball_zero_iff] at hy
  rw [he,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖y‖⁻¹),
    inv_mul_cancel₀ hp.ne',mul_one,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr hy),slack]
  nlinarith

theorem rim_point_norm (hu : u ∈ Icc (0:ℝ) 1) (hx : x ∈ closedBall (0:ℂ) 1)
    (hy : y ∈ closedBall (0:ℂ) 1) (hp : 0 ≤ p) :
    ‖(u,x,y,phaseFraction p)‖ ≤ 1 := by
  simp only [Prod.norm_def,max_le_iff]
  exact ⟨by rw [Real.norm_of_nonneg hu.1]; exact hu.2,mem_closedBall_zero_iff.mp hx,
    mem_closedBall_zero_iff.mp hy,fraction_norm hp⟩

theorem rim_point_change (hx : x ∈ D) (hy : y ∈ D) (u P : ℝ) :
    slack y * ‖(u,x,y,P)-(u,‖y‖⁻¹ • y,‖y‖⁻¹ • y,P)‖ ≤ 7 * rayPhase (slack y) y x := by
  have hp := slack_pos hy
  have he := radial_near hy
  have ha : ‖(u,x,y,P)-(u,‖y‖⁻¹ • y,‖y‖⁻¹ • y,P)‖ ≤ ‖x-y‖+slack y := by
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_le_iff]
    exact ⟨by positivity,(norm_sub_le_norm_sub_add_norm_sub x y _).trans
      (by gcongr),by linarith [norm_nonneg (x-y)],by positivity⟩
  refine (mul_le_mul_of_nonneg_left ha hp.le).trans ?_
  nlinarith [ray_separation hx hy,phase_floor hx hp.le y,sq_nonneg (slack y-‖x-y‖)]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WallChangePhase -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {j : ℝ}

def rimRatio (s d B : ℝ) := (d+B)/(4*s)

theorem rim_phase (hk : 0 < k) (hkj : k ≤ j) (hjs : j ≤ s) (hst : s ≤ t)
    (hd : 0 ≤ d) (hB : 0 ≤ B) (hb : b^2 ≤ 4*(d+B)) :
    0 ≤ rimRatio s d B ∧ rimRatio s d B ≤ jointPhase k j d B ∧
    d ≤ 4*k*jointPhase k j d B ∧ b^2 ≤ 16*t*jointPhase k j d B := by
  have hj := hk.trans_le hkj
  have hs := hj.trans_le hjs
  have ht := hs.trans_le hst
  have he : d/(4*s) ≤ d/(4*k) := by gcongr; exact hkj.trans hjs
  have ha : B/(4*s) ≤ B/(4*j) := by gcongr
  have hp : rimRatio s d B ≤ jointPhase k j d B := by
    rw [rimRatio,add_div]
    exact add_le_add he ha
  refine ⟨by unfold rimRatio; positivity,hp,?_,?_⟩
  · unfold jointPhase
    field_simp
    nlinarith
  · refine hb.trans (le_trans (le_of_eq (show 4*(d+B) = 16*s*rimRatio s d B by
      unfold rimRatio;field_simp;ring)) ?_)
    have hr : 0 ≤ rimRatio s d B := by unfold rimRatio; positivity
    gcongr

theorem rim_poly (hs : 0 < s) (hp : 0 ≤ p) (hpu : p ≤ U) :
    4*s*p * (1+p) ≤ 4*s*(1+U)^4 := by
  have hu := hp.trans hpu
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ 1+U) (by decide : 2 ≤ 4))
  rw [sq]
  gcongr
  linarith

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WallChangeUnit -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {j : ℝ}

def changeUnit (q : ℂ → ℝ) (u s k j : ℝ) (y x X Y : ℂ) :=
  let d := ‖x-y‖^2
  let B := slack y*slack x
  let P := rimRatio s d B
  slack y * (1+P) * dampedValue (rimAmplitude q) (rimWidth q)
    (u,X,Y,phaseFraction P) (jointPhase k j d B)

def changeMajor (K L : ℝ) := changeCost K L * 28 * quarticCost L

theorem change_one (H : GaussianData (rimAmplitude q) (rimWidth q) 1 K L)
    (hu : u ∈ Icc (0:ℝ) 1) (hk : 0 < k) (hkj : k ≤ j) (hjs : j ≤ s) (hst : s ≤ t)
    (hx : x ∈ D) (hy : y ∈ D) :
    ‖changeUnit q u s k j y x x y -
      changeUnit q u s k j y x (‖y‖⁻¹ • y) (‖y‖⁻¹ • y)‖ ≤
      changeMajor K L * s * wallFactor (L*t) (L*k) (slack y) (‖x-y‖^2) := by
  have hs := hk.trans_le (hkj.trans hjs)
  have ht := hs.trans_le hst
  have hb := slack_pos hy
  have hc := H.cost
  let P := rimRatio s (‖x-y‖^2) (slack y*slack x)
  let U := jointPhase k j (‖x-y‖^2) (slack y*slack x)
  obtain ⟨hp,hpu,hd,he⟩ := rim_phase hk hkj hjs hst (sq_nonneg _)
    (mul_pos hb (slack_pos hx)).le (ray_separation hx hy)
  have hU : 0 ≤ U := hp.trans hpu
  have hP : 0 ≤ P := hp
  let v := (u,x,y,phaseFraction P)
  let v' := (u,‖y‖⁻¹ • y,‖y‖⁻¹ • y,phaseFraction P)
  have hv : ‖v‖ ≤ 1 := rim_point_norm hu (ball_subset_closedBall hx) (ball_subset_closedBall hy) hp
  have hv' : ‖v'‖ ≤ 1 := rim_point_norm hu (radial_closed y) (radial_closed y) hp
  have hw : slack y * ‖v-v'‖ * (1+P) ≤ 7*(4*s*(1+U)^4) := by
    refine (mul_le_mul_of_nonneg_right (rim_point_change hx hy u (phaseFraction P))
      (by positivity : 0 ≤ 1+P)).trans ?_
    rw [show rayPhase (slack y) y x = 4*s*P by
      unfold P rimRatio rayPhase; field_simp, mul_assoc 7]
    exact mul_le_mul_of_nonneg_left (rim_poly hs hp hpu) (by norm_num)
  dsimp only [changeUnit]
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg (mul_nonneg hb.le (by positivity : 0 ≤ 1+P))]
  refine (mul_le_mul_of_nonneg_left (H.change hv hv' hU) (by positivity : 0 ≤ slack y*(1+P))).trans ?_
  calc
    _ = changeCost K L * (slack y * ‖v-v'‖ * (1+P)) * Real.exp (-(U/L)) := by
      dsimp only [v,v',U,P]; ring
    _ ≤ changeCost K L * (7*(4*s*(1+U)^4)) * Real.exp (-(U/L)) := by gcongr
    _ = changeCost K L * 28 * s * ((1+U)^4 * Real.exp (-(U/L))) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (cross_decay H.pos ht hk hU hd he)
        (by positivity : 0 ≤ changeCost K L * 28 * s)).trans_eq ?_
      unfold changeMajor
      ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WallChangeIdentity -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {j : ℝ}

def changeWall (q : ℂ → ℝ) (u s k : ℝ) (y x X Y : ℂ) :=
  changeUnit q u s k s y x X Y - changeUnit q u s k k y x X Y

theorem ratio_product (hs : 0 < s) (hd : 0 ≤ d) (hb : 0 ≤ B) (m : ℝ) :
    (1+rimRatio s d B) * (1-phaseFraction (rimRatio s d B) -
      m*phaseFraction (rimRatio s d B)) = 1-(m*d+m*B)/(4*s) := by
  rw [fraction_ratio (by unfold rimRatio; positivity)]
  unfold rimRatio
  ring

theorem change_identity (hs : 0 < s) (hx : x ∈ D) (hy : y ∈ D)
    (q : ℂ → ℝ) (u k : ℝ) (X Y : ℂ) :
    changeWall q u s k y x X Y =
      let w := pathRoot q u
      q Y * w Y^2 * (slack y * rimSpeed w Y X *
        fluxDensity s k (w X*w Y*‖x-y‖^2) (w X*w Y*(slack y*slack x))) := by
  dsimp only [changeWall,changeUnit,dampedValue,rimAmplitude,rimWidth]
  rw [← joint_weight,← joint_weight,fluxDensity,← ratio_product hs
      (sq_nonneg _) (mul_pos (slack_pos hy) (slack_pos hx)).le]
  ring

theorem change_exact (hs : 0 < s) (hx : x ∈ D) (hy : y ∈ D)
    (q : ℂ → ℝ) (u k : ℝ) :
    changeWall q u s k y x x y =
      weightedFault q (pathRoot q u) (wallFault (pathRoot q u) s k) y x :=
  change_identity hs hx hy q u k x y

def wallRim (q : ℂ → ℝ) (u s k : ℝ) (y x : ℂ) :=
  changeWall q u s k y x (‖y‖⁻¹ • y) (‖y‖⁻¹ • y)

theorem change_error (H : GaussianData (rimAmplitude q) (rimWidth q) 1 K L)
    (hu : u ∈ Icc (0:ℝ) 1) (hk : 0 < k) (hks : k ≤ s) (hst : s ≤ t)
    (hx : x ∈ D) (hy : y ∈ D) :
    ‖weightedFault q (pathRoot q u) (wallFault (pathRoot q u) s k) y x -
      wallRim q u s k y x‖ ≤ 2*changeMajor K L*s*wallFactor (L*t) (L*k) (slack y) (‖x-y‖^2) := by
  rw [← change_exact (hk.trans_le hks) hx hy,wallRim,changeWall,changeWall,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add (change_one H hu hk hks le_rfl hst hx hy)
    (change_one H hu hk le_rfl hks hst hx hy)).trans_eq (by ring))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WallChangeFrozen -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {j : ℝ}

include hq in
theorem change_frozen (hs : 0 < s) (hx : x ∈ D) (hy : y ∈ D) (a u : ℝ) :
    fluxScale a s * wallRim q u s (fuse a s) y x =
    let z := ‖y‖⁻¹ • y
    let σ := line flat q u
    q z*(1+polarDerivative σ z)*constantWall (diskDensity σ z) a s y x := by
  let z := ‖y‖⁻¹ • y
  let σ := line flat q u
  have he : fderiv ℝ (pathRoot q u) z z = pathRoot q u z * polarDerivative σ z :=
    congrFun (disk_exponential (disk_line_smooth hq u) z) z
  rw [wallRim,change_identity hs hx hy]
  dsimp only
  rw [constantWall,density_square,rimSpeed,he]
  change _ = q z * (1 + polarDerivative σ z) * (fluxScale a s * ((pathRoot q u z ^ 2)^2 *
    (slack y * fluxDensity s (fuse a s) (pathRoot q u z ^ 2 * ‖x-y‖^2)
      (pathRoot q u z ^ 2 * (slack y * slack x)))))
  simp only [sq,z,σ]
  ring

include hq hσ in
theorem angular_wall_int (a s : ℝ) :
    IntegrableOn (fun y => angularWall σ q a s (‖y‖⁻¹ • y) y) D := by
  have hc := angular_wall_cont hq hσ a s
  have hk := isCompact_closedBall (0:ℂ) 1
  obtain ⟨K,hK⟩ := (hk.prod hk).exists_bound_of_continuousOn hc.continuousOn
  refine (disk_int (continuous_const (y := K))).mono' ?_ ?_
  · exact (hc.measurable.comp
      ((measurable_id.norm.inv.smul measurable_id).prodMk measurable_id)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  exact hK _ (show (‖y‖⁻¹ • y,y) ∈ closedBall (0:ℂ) 1 ×ˢ closedBall (0:ℂ) 1 from
    ⟨radial_closed y,ball_subset_closedBall hy⟩)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WallChangeMass -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {j : ℝ}

include hq in
theorem change_mass (hs : 0 < s) (a u : ℝ) :
    let F := weightedFault q (pathRoot q u) (wallFault (pathRoot q u) s (fuse a s))
    fluxScale a s * pairMass F - frozenWall (line flat q u) q (a+s) s =
    fluxScale a s * pairMass (fun y x => F y x - wallRim q u s (fuse a s) y x) := by
  intro F
  have hw : ContDiff ℝ ∞ (pathRoot q u) := metricRoot_smooth (disk_line_smooth hq u)
  have hf : Continuous (Function.uncurry F) := weighted_pair_cont hq hw (wall_pair_cont hw s _)
  have hcol := integral_column_cont hf measurableSet_ball (Subset.refl D)
  rw [frozenWall,add_sub_cancel_right,pairMass,pairMass,← integral_const_mul,← integral_const_mul,
    ← integral_sub ((disk_int hcol).const_mul _) (angular_wall_int hq (disk_line_smooth hq u) a s)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  let z := ‖y‖⁻¹ • y
  let σ := line flat q u
  let m := diskDensity σ z
  have hc : Continuous (constantWall m a s y) := by
    unfold constantWall slack fluxDensity fluxGaussian
    fun_prop
  simp only [angularWall,wallColumn,← integral_const_mul]
  rw [← integral_sub ((disk_int (column_cont hf y)).const_mul _)
    ((disk_int hc).const_mul (q z*(1+polarDerivative σ z)))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  simp only [mul_sub,change_frozen hq hs hx hy]
  rfl

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WallChangeUniform -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {j : ℝ}

include hq in
theorem change_uniform :
    ∃ C : ℝ, ∀ u ∈ Icc (0:ℝ) 1, ∀ t s : ℝ, s ∈ Ioo 0 t →
      let w := metricRoot (line flat q u)
      ‖fluxScale (t-s) s * pairMass (weightedFault q w (wallFault w s (fuse (t-s) s))) -
        frozenWall (line flat q u) q t s‖ ≤ C*(Real.sqrt t/t) := by
  obtain ⟨K,L,H⟩ := rim_gaussian hq
  have hA : 0 ≤ 2*changeMajor K L := by
    have hc := H.cost
    unfold changeMajor quarticCost
    positivity
  refine ⟨localizedCost (2*changeMajor K L) L,fun u hu t s hs => ?_⟩
  have ha := sub_pos.mpr hs.2
  have he := change_mass hq hs.1 (t-s) u
  rw [sub_add_cancel] at he
  rw [← mul_div_assoc]
  dsimp only at he ⊢
  rw [show metricRoot (line flat q u) = pathRoot q u by rfl,he]
  exact localized_scaled hs H.pos hA (fun y hy x hx =>
    change_error H hu (fuse_pos ha hs.1) (fuse_le ha hs.1) hs.2.le hx hy)

include hq in
theorem wall_uniform :
    ∃ C : ℝ, ∀ u ∈ Icc (0:ℝ) 1, ∀ t s : ℝ, s ∈ Ioo 0 t →
      let w := metricRoot (line flat q u)
      ‖fluxScale (t-s) s * pairMass (weightedFault q w (wallFault w s (fuse (t-s) s))) -
        bulkTime t s * wallMean (line flat q u) q‖ ≤ C*(Real.sqrt t/t) := by
  obtain ⟨A,ha⟩ := change_uniform hq
  obtain ⟨B,hb⟩ := frozen_wall_uniform hq
  refine ⟨A+B,fun u hu t s hs => ?_⟩
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (frozenWall (line flat q u) q t s) _).trans
    (add_le_add (ha u hu t s hs) (hb u hu t s hs))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirectJetTaylor -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000


open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {N : ℝ} {v : ℂ}
variable (hn : ∀ e : ℂ, ‖e‖ ≤ 1 → ∀ z ∈ D, ‖fderiv ℝ (fderiv ℝ (direction w e)) z‖ ≤ N)

include hw in
theorem direction_diff (v z x : ℂ) :
    fderiv ℝ (direction w v) x z = fderiv ℝ (fderiv ℝ w) x z v := by
  have hd := ((hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have he := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hd
  exact congrArg (fun T : ℂ →L[ℝ] ℝ => T z) he.fderiv

include hw hn in
theorem disk_taylor_gradient (hx : x ∈ D) (hy : y ∈ D) (hr : r ∈ Ico (0:ℝ) 1) :
    ‖fderiv ℝ w (x+r • (y-x)) (y-x) - fderiv ℝ w x (y-x) -
      r * fderiv ℝ (fderiv ℝ w) x (y-x) (y-x)‖ ≤ N * ‖y-x‖^3 := by
  by_cases hv : y-x = 0
  · simp [hv]
  have hz : x+r • (y-x) ∈ D :=
    (convex_ball (0:ℂ) (1:ℝ)).add_smul_sub_mem hx hy ⟨hr.1,hr.2.le⟩
  let e := ‖y-x‖⁻¹ • (y-x)
  have he := mem_closedBall_zero_iff.mp (radial_closed (y-x))
  have hN : 0 ≤ N := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ (direction w e)) x)) (hn e he x hx)
  have ht := disk_taylor (direction_smooth hw e) (hn e he) hx hz
  rw [direction_diff hw,norm_sub_rev x _,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.1] at ht
  have hp := mul_le_of_le_one_left (norm_nonneg (y-x)) hr.2.le
  have hh : ‖y-x‖ • e = y-x := smul_inv_smul₀ (norm_pos_iff.mpr hv).ne' _
  have hl := mul_le_mul_of_nonneg_left ht (norm_nonneg (y-x))
  rw [← Real.norm_of_nonneg (norm_nonneg (y-x)),← norm_smul] at hl
  simp only [smul_sub,direction,← map_smul,hh] at hl
  simp only [← smul_sub,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,norm_norm] at hl
  refine hl.trans ?_
  rw [pow_succ _ 2,mul_comm ‖y-x‖,← mul_assoc N]
  have hr0 := hr.1
  gcongr

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirectJetCubic -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {N : ℝ} {v : ℂ}
variable (hn : ∀ e : ℂ, ‖e‖ ≤ 1 → ∀ z ∈ D, ‖fderiv ℝ (fderiv ℝ (direction w e)) z‖ ≤ N)

include hw hn in
theorem disk_cubic (hx : x ∈ D) (hy : y ∈ D) :
    ‖w y - w x - fderiv ℝ w x (y-x) -
      fderiv ℝ (fderiv ℝ w) x (y-x) (y-x)/2‖ ≤ N*‖y-x‖^3 := by
  let v := y-x
  let A := fderiv ℝ w x v
  let B := fderiv ℝ (fderiv ℝ w) x v v
  let f := fun r : ℝ => w (x+r • v) - r*A - r^2*B/2
  let g := fun r : ℝ => fderiv ℝ w (x+r • v) v - A - r*B
  have he (r : ℝ) : HasDerivAt f (g r) r := by
    have h1 : HasDerivAt (fun t : ℝ => x+t • v) v r := by
      simpa using (((hasDerivAt_id' r).smul_const v).const_add x)
    have h2 := (hw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r h1
    have h3 := (h2.sub ((hasDerivAt_id' r).mul_const A)).sub
      ((((hasDerivAt_id' r).pow 2).mul_const B).div_const 2)
    convert h3 using 1
    unfold g
    simp only [Nat.cast_ofNat]
    ring
  have hh : ‖f 1 - f 0‖ ≤ N*‖y-x‖^3 :=
    norm_image_sub_le_of_norm_deriv_le_segment_01' (f' := g)
      (fun r _ => (he r).hasDerivWithinAt) (fun _ hr => disk_taylor_gradient hw hn hx hy hr)
  simp only [f,v,A,B,one_smul,zero_smul,add_zero,one_pow,one_mul,
    zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_div,sub_zero,add_sub_cancel] at hh
  exact (le_of_eq (congrArg (fun d : ℝ => ‖d‖) (by ring))).trans hh

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirectJetPath -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {N : ℝ} {v : ℂ}
variable (hn : ∀ e : ℂ, ‖e‖ ≤ 1 → ∀ z ∈ D, ‖fderiv ℝ (fderiv ℝ (direction w e)) z‖ ≤ N)

def rootDirection (q : ℂ → ℝ) (p : ℝ × ℂ) := direction (pathRoot q p.1) p.2

include hq in
theorem root_direction_smooth : ContDiff ℝ ∞ (Function.uncurry (rootDirection q)) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (pathRoot q)) :=
    optical_path hq (σ := flat) contDiff_const
  have h1 : ContDiff ℝ ∞ (fun v : (ℝ × ℂ) × ℂ => v.1.1) := contDiff_fst.fst
  have h2 : ContDiff ℝ ∞ (fun v : (ℝ × ℂ) × ℂ => v.1.2) := contDiff_fst.snd
  have h3 : ContDiff ℝ ∞ (fun v : (ℝ × ℂ) × ℂ => v.2) := contDiff_snd
  exact ((family_derivative (W := pathRoot q) h).comp (h1.prodMk h3)).clm_apply h2

include hq in
theorem root_third :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ u ∈ Icc (0:ℝ) 1, ∀ e : ℂ, ‖e‖ ≤ 1 → ∀ z ∈ D,
      ‖fderiv ℝ (fderiv ℝ (direction (pathRoot q u) e)) z‖ ≤ N := by
  have hk := isCompact_closedBall (0:ℂ) 1
  obtain ⟨N,hN⟩ := (((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hk).prod hk).exists_bound_of_continuousOn
    (f := fun p : (ℝ × ℂ) × ℂ => fderiv ℝ (fderiv ℝ (rootDirection q p.1)) p.2)
    (family_second (W := rootDirection q) (root_direction_smooth hq)).continuous.continuousOn
  exact ⟨max 0 N,le_max_left _ _,fun u hu e he z hz =>
    le_max_of_le_right (hN ((u,e),z)
      ⟨⟨hu,mem_closedBall_zero_iff.mpr he⟩,ball_subset_closedBall hz⟩)⟩

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirectJetTilt -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {N : ℝ} {v : ℂ}
variable (hn : ∀ e : ℂ, ‖e‖ ≤ 1 → ∀ z ∈ D, ‖fderiv ℝ (fderiv ℝ (direction w e)) z‖ ≤ N)

include h hn in
theorem OpticalBounds.tilt_cubic (hx : x ∈ D) (hy : y ∈ D) :
    ‖rayTilt w 0 y x - quadraticTilt w x (y-x)‖ ≤ (M*N+M^2)*‖y-x‖^3 := by
  have hm := h.pos
  have he := disk_cubic h.smooth hn hx hy
  have hd := disk_taylor h.smooth h.second hx hy
  rw [norm_sub_rev x y] at hd
  rw [show rayTilt w 0 y x - quadraticTilt w x (y-x) =
    w x * (w y - w x - fderiv ℝ w x (y-x) - fderiv ℝ (fderiv ℝ w) x (y-x) (y-x)/2) -
      (w y - w x - fderiv ℝ w x (y-x)) * fderiv ℝ w x (y-x) by
        rw [tilt_cancellation,quadraticTilt,show x-y = -(y-x) by abel,map_neg];ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul (h.value hx) he (norm_nonneg _) hm.le)
    (mul_le_mul hd (h.linear hx _) (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

include h in
theorem OpticalBounds.quadratic (hx : x ∈ D) (v : ℂ) :
    ‖quadraticTilt w x v‖ ≤ 2*M^2 * ‖v‖^2 := by
  have hm := h.pos
  have he : ‖fderiv ℝ (fderiv ℝ w) x v v‖ ≤ M*‖v‖*‖v‖ :=
    ((fderiv ℝ (fderiv ℝ w) x v).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (((fderiv ℝ (fderiv ℝ w) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (h.second x hx) (norm_nonneg _))) (norm_nonneg _))
  unfold quadraticTilt
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_mul,norm_pow,Real.norm_ofNat]
  calc
    _ ≤ M*(M*‖v‖*‖v‖)/2 + (M*‖v‖)^2 := by
      gcongr
      · exact h.value hx
      · exact h.linear hx _
    _ ≤ _ := by linarith [sq_nonneg (M*‖v‖)]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirectJetPoints -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {N : ℝ} {v : ℂ}
variable (hn : ∀ e : ℂ, ‖e‖ ≤ 1 → ∀ z ∈ D, ‖fderiv ℝ (fderiv ℝ (direction w e)) z‖ ≤ N)

abbrev JetPoint := ℝ × ℂ × ℂ × ℝ × ℝ

def referencePoint (w : ℂ → ℝ) (u s : ℝ) (x v : ℂ) : JetPoint :=
  (u,x,x,phaseFraction (‖v‖^2/(4*s)),quadraticTilt w x v / ‖v‖^2)

def actualPoint (w : ℂ → ℝ) (u s : ℝ) (x y : ℂ) : JetPoint :=
  (u,x,y,phaseFraction (‖y-x‖^2/(4*s)),rayTilt w 0 y x / ‖y-x‖^2)

theorem normalized_norm (hA : 0 ≤ A) (hc : ‖d‖ ≤ A*‖v‖^2) : ‖d/‖v‖^2‖ ≤ A := by
  by_cases hv : v = 0
  · simpa [hv] using hA
  rw [norm_div,norm_pow,norm_norm,div_le_iff₀ (by positivity)]
  exact hc

include h in
theorem OpticalBounds.reference_norm (hu : u ∈ Icc (0:ℝ) 1) (hs : 0 < s) (hx : x ∈ D) (v : ℂ) :
    ‖referencePoint w u s x v‖ ≤ 2*M^2 := by
  have hm : 1 ≤ 2*M^2 := by nlinarith [h.heavy]
  have hu' : ‖u‖ ≤ 1 := by rw [Real.norm_of_nonneg hu.1]; exact hu.2
  have hx' := (mem_ball_zero_iff.mp hx).le.trans hm
  simp only [referencePoint,Prod.norm_def,max_le_iff]
  exact ⟨hu'.trans hm,hx',hx',(fraction_norm (by positivity)).trans hm,
    normalized_norm (by positivity) (h.quadratic hx v)⟩

include h in
theorem OpticalBounds.actual_norm (hu : u ∈ Icc (0:ℝ) 1) (hs : 0 < s) (hx : x ∈ D) (hy : y ∈ D) :
    ‖actualPoint w u s x y‖ ≤ 2*M^2 := by
  have hm : 1 ≤ 2*M^2 := by nlinarith [h.heavy]
  have hu' : ‖u‖ ≤ 1 := by rw [Real.norm_of_nonneg hu.1]; exact hu.2
  have he := h.tilt hx hy (le_refl 0)
  simp only [rayPhase,zero_mul,add_zero,norm_sub_rev x y] at he
  simp only [actualPoint,Prod.norm_def,max_le_iff]
  exact ⟨hu'.trans hm,(mem_ball_zero_iff.mp hx).le.trans hm,(mem_ball_zero_iff.mp hy).le.trans hm,
    (fraction_norm (by positivity)).trans hm,normalized_norm (by positivity) he⟩

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirectJetDistance -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {N : ℝ} {v : ℂ}
variable (hn : ∀ e : ℂ, ‖e‖ ≤ 1 → ∀ z ∈ D, ‖fderiv ℝ (fderiv ℝ (direction w e)) z‖ ≤ N)

def jetDistance (M N : ℝ) := 1+(M*N+M^2)

include h hn in
theorem OpticalBounds.point_distance (hx : x ∈ D) (hy : y ∈ D) (u s : ℝ) :
    ‖actualPoint w u s x y - referencePoint w u s x (y-x)‖ ≤
      jetDistance M N * ‖y-x‖ := by
  have hm := h.pos
  have hN : 0 ≤ N := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ (direction w 0)) x))
    (hn 0 (by simp) x hx)
  have he := h.tilt_cubic hn hx hy
  have hp : ‖y-x‖ ≤ jetDistance M N * ‖y-x‖ := by
    apply le_mul_of_one_le_left (norm_nonneg _)
    exact le_add_of_nonneg_right (by positivity)
  have hz := (norm_nonneg _).trans hp
  simp only [actualPoint,referencePoint,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,
    norm_zero,max_le_iff]
  refine ⟨hz,hz,hp,hz,?_⟩
  rw [← sub_div]
  refine normalized_norm hz ?_
  unfold jetDistance
  refine he.trans ?_
  rw [pow_succ _ 2,mul_comm (‖y-x‖^2),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)) (sq_nonneg _)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirectJetSmooth -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {N : ℝ} {v : ℂ}
variable (hn : ∀ e : ℂ, ‖e‖ ≤ 1 → ∀ z ∈ D, ‖fderiv ℝ (fderiv ℝ (direction w e)) z‖ ≤ N)

include hq in
theorem root_gradient_smooth :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => gradientSq (pathRoot q p.1) p.2) := by
  have hw : ContDiff ℝ ∞ (Function.uncurry (pathRoot q)) :=
    optical_path hq (σ := flat) contDiff_const
  have hd := family_derivative hw
  exact ((hd.clm_apply contDiff_const).pow 2).add ((hd.clm_apply contDiff_const).pow 2)

include hq in
theorem root_lap_smooth :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => (Δ (pathRoot q p.1)) p.2) := by
  have hw : ContDiff ℝ ∞ (Function.uncurry (pathRoot q)) :=
    optical_path hq (σ := flat) contDiff_const
  have hd := family_second hw
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact ((hd.clm_apply contDiff_const).clm_apply contDiff_const).add
    ((hd.clm_apply contDiff_const).clm_apply contDiff_const)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirectJetAmplitude -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {N : ℝ} {v : ℂ}
variable (hn : ∀ e : ℂ, ‖e‖ ≤ 1 → ∀ z ∈ D, ‖fderiv ℝ (fderiv ℝ (direction w e)) z‖ ≤ N)

def jetWidth (q : ℂ → ℝ) (v : JetPoint) :=
  pathRoot q v.1 v.2.1 * pathRoot q v.1 v.2.2.1

def jetShape (a m l g c τ : ℝ) :=
  τ*(1-c-m*c) + a*l*(1-c)/4 - a^2*g*c/4

def jetAmplitude (q : ℂ → ℝ) (v : JetPoint) :=
  let w := pathRoot q v.1
  let x := v.2.1
  let y := v.2.2.1
  q y * w y ^ 2 * jetShape (w y) (jetWidth q v) ((Δ w) x)
    (gradientSq w x) v.2.2.2.1 v.2.2.2.2

theorem jet_positive (q : ℂ → ℝ) (v : JetPoint) : 0 < jetWidth q v :=
  mul_pos (metricRoot_pos _ _) (metricRoot_pos _ _)

include hq in
theorem jet_gaussian (M : ℝ) :
    ∃ K L, GaussianData (jetAmplitude q) (jetWidth q) (2*M^2) K L := by
  have he : ContDiff ℝ ∞ (Function.uncurry (pathRoot q)) :=
    optical_path hq (σ := flat) contDiff_const
  have h1 : ContDiff ℝ ∞ (fun v : JetPoint => v.1) := contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun v : JetPoint => v.2.1) := contDiff_snd.fst
  have h3 : ContDiff ℝ ∞ (fun v : JetPoint => v.2.2.1) := contDiff_snd.snd.fst
  have h4 : ContDiff ℝ ∞ (fun v : JetPoint => v.2.2.2.1) := contDiff_snd.snd.snd.fst
  have h5 : ContDiff ℝ ∞ (fun v : JetPoint => v.2.2.2.2) := contDiff_snd.snd.snd.snd
  have hx := he.comp (h1.prodMk h2)
  have hy := he.comp (h1.prodMk h3)
  have hl := (root_lap_smooth hq).comp (h1.prodMk h2)
  have hg := (root_gradient_smooth hq).comp (h1.prodMk h2)
  have hd : ContDiff ℝ ∞ (jetWidth q) := hx.mul hy
  refine gaussian_data ?_ hd (jet_positive q) (by positivity)
  have hr := (contDiff_const (𝕜 := ℝ) (c := (1:ℝ)) |>.sub h4)
  have hc := h5.mul (hr.sub (hd.mul h4))
  have hp := (((hy.mul hl).mul hr).div_const 4)
  have ht := ((((hy.pow 2).mul hg).mul h4).div_const 4)
  exact ((hq.comp h3).mul (hy.pow 2)).mul ((hc.add hp).sub ht)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirectMassShape -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {N : ℝ} {v : ℂ}
variable (hn : ∀ e : ℂ, ‖e‖ ≤ 1 → ∀ z ∈ D, ‖fderiv ℝ (fderiv ℝ (direction w e)) z‖ ≤ N)

variable (H : GaussianData (jetAmplitude q) (jetWidth q) (2*M^2) K L)

def jetScale (s d : ℝ) := d*(1+d/(4*s))

theorem jet_shape_id (hs : 0 < s) (hd : 0 ≤ d) (a m l g T : ℝ) (hT : d = 0 → T = 0) :
    jetScale s d * jetShape a m l g (phaseFraction (d/(4*s))) (T/d) =
      T*speedRatio m s d + a*d*l/4 - (a*d)^2*g/(16*s) := by
  rcases hd.eq_or_lt with hd|hd
  · rw [hT hd.symm,← hd]
    simp [jetScale]
  have h : 0 < 1+d/(4*s) := by positivity
  unfold jetScale jetShape phaseFraction speedRatio
  field_simp
  ring

def jetValue (q : ℂ → ℝ) (s k d : ℝ) (v : JetPoint) :=
  jetScale s d * dampedValue (jetAmplitude q) (jetWidth q) v (d/(4*k))

theorem jet_value_id (hs : 0 < s) (hd : 0 ≤ d) (q : ℂ → ℝ) (u k T : ℝ)
    (hT : d = 0 → T = 0) (x y : ℂ) :
    jetValue q s k d (u,x,y,phaseFraction (d/(4*s)),T/d) =
      let w := pathRoot q u
      q y * w y ^ 2 * (fluxGaussian k (w x*w y*d) *
        (T*speedRatio (w x*w y) s d + w y*d*(Δ w) x/4 -
          (w y*d)^2*gradientSq w x/(16*s))) := by
  dsimp only [jetValue,dampedValue,jetAmplitude,jetWidth]
  rw [← jet_shape_id hs hd _ _ _ _ T hT, fluxGaussian]
  ring_nf

end DiskDet.Sobolev.DirichletHeat

end
end
