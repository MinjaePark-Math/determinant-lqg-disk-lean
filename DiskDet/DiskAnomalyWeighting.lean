import DiskDet.DirectMassShape
import DiskDet.DiskFactorization

/-! ## DirectMassIdentity -/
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

theorem jet_reference (hs : 0 < s) (hk : 0 < k) (q : ℂ → ℝ) (u : ℝ) (x v : ℂ) :
    quadraticDensity (line flat q u) q s k x v =
      jetValue q s k (‖v‖^2) (referencePoint (pathRoot q u) u s x v) := by
  let w := pathRoot q u
  have he : ‖v‖^2 = 0 → quadraticTilt w x v = 0 := by
    intro h
    have hv : v = 0 := by simpa using h
    simp [hv,quadraticTilt]
  have hp : 0 < w x := metricRoot_pos _ _
  rw [referencePoint,jet_value_id hs (sq_nonneg _) q u k _ he]
  dsimp only [quadraticDensity,quadraticSymbol]
  rw [show metricRoot (line flat q u) = w by rfl,← flux_rescale (sq_pos_of_pos hp) hk]
  simp only [sq,w,pathRoot]
  ring

theorem jet_actual (hs : 0 < s) (q : ℂ → ℝ) (u k : ℝ) (x y : ℂ) :
    weightedFault q (pathRoot q u) (innerFault (pathRoot q u) s k) y x =
      jetValue q s k (‖y-x‖^2) (actualPoint (pathRoot q u) u s x y) := by
  have he : ‖y-x‖^2 = 0 → rayTilt (pathRoot q u) 0 y x = 0 := by
    intro h
    have hv : y = x := by simpa [sub_eq_zero] using h
    simp [hv,tilt_cancellation]
  rw [actualPoint,jet_value_id hs (sq_nonneg _) q u k _ he,weightedFault,innerFault,
    ray_weight_flat,interiorSymbol,norm_sub_rev x y]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirectMassScale -/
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

theorem jet_radius (hk : 0 < k) (hks : k ≤ s) (hst : s ≤ t) (v : ℂ) :
    ‖v‖ ≤ Real.sqrt t*(1+‖v‖^2/(4*k)) := by
  have ht := (hk.trans_le hks).trans_le hst
  have hr : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  calc
    _ ≤ Real.sqrt t*(1+‖v‖^2/(4*t)) := by
      have he := sq_nonneg (‖v‖-2*Real.sqrt t)
      rw [show Real.sqrt t*(1+‖v‖^2/(4*t)) =
        (4*t+‖v‖^2)/(4*Real.sqrt t) by field_simp;rw [Real.sq_sqrt ht.le]]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt ht.le]
    _ ≤ _ := by gcongr; exact hks.trans hst

theorem jet_polynomial (hk : 0 < k) (hks : k ≤ s) (hd : 0 ≤ d) :
    jetScale s d * (1+d/(4*k)) ≤ 4*s*(1+d/(4*k))^4 := by
  have hs := hk.trans_le hks
  have h : 0 ≤ d/(4*k) := by positivity
  have hp : d/(4*s) ≤ d/(4*k) := by gcongr
  have he : d ≤ 4*s*(1+d/(4*k)) := by
    rw [mul_comm (4*s),← div_le_iff₀ (by positivity)]
    linarith
  calc
    _ ≤ 4*s*(1+d/(4*k))*(1+d/(4*k))*(1+d/(4*k)) := by
      unfold jetScale
      gcongr
    _ = 4*s*(1+d/(4*k))^3 := by ring
    _ ≤ _ := by gcongr <;> linarith

theorem jet_scale_bound (hk : 0 < k) (hks : k ≤ s) (hd : 0 ≤ d) :
    jetScale s d ≤ 4*s*(1+d/(4*k))^4 := by
  have hs := hk.trans_le hks
  exact (le_mul_of_one_le_right (by unfold jetScale; positivity)
    (le_add_of_nonneg_right (by positivity))).trans (jet_polynomial hk hks hd)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirectMassLipschitz -/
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

def jetCost (K L A : ℝ) := 4*changeCost K L*A*quarticCost L

theorem jet_flux_decay (hL : 0 < L) (hk : 0 < k) (hd : 0 ≤ d) :
    (1+d/(4*k))^4 * Real.exp (-(d/(4*k)/L)) ≤ quarticCost L * fluxGaussian (4*(L*k)) d := by
  refine (quartic_decay hL (by positivity : 0 ≤ d/(4*k))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by unfold quarticCost; positivity)
  rw [fluxGaussian,Real.exp_le_exp]
  field_simp
  linarith

include H in
theorem jet_lipschitz {V W : JetPoint} (hv : ‖V‖ ≤ 2*M^2) (hw' : ‖W‖ ≤ 2*M^2)
    (hA : 0 ≤ A) (hd : ‖V-W‖ ≤ A*‖v‖)
    (hk : 0 < k) (hks : k ≤ s) (hst : s ≤ t) :
    ‖jetValue q s k (‖v‖^2) V - jetValue q s k (‖v‖^2) W‖ ≤
      jetCost K L A*s*Real.sqrt t * fluxGaussian (4*(L*k)) (‖v‖^2) := by
  have hs := hk.trans_le hks
  have hc := H.cost
  have hp : 0 ≤ jetScale s (‖v‖^2) := by unfold jetScale; positivity
  let U := ‖v‖^2/(4*k)
  have hu : 0 ≤ U := by unfold U; positivity
  have hh := hd.trans (mul_le_mul_of_nonneg_left (jet_radius hk hks hst v) hA)
  rw [jetValue,jetValue,← mul_sub,norm_mul,Real.norm_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left (H.change hv hw' hu) hp).trans ?_
  calc
    _ ≤ jetScale s (‖v‖^2)*(changeCost K L*(A*(Real.sqrt t*(1+U)))*Real.exp (-(U/L))) := by
      gcongr
    _ = (changeCost K L*A*Real.sqrt t)*(jetScale s (‖v‖^2)*(1+U))*Real.exp (-(U/L)) := by ring
    _ ≤ (changeCost K L*A*Real.sqrt t)*(4*s*(1+U)^4)*Real.exp (-(U/L)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (jet_polynomial hk hks (sq_nonneg ‖v‖)) (by positivity)) (Real.exp_pos _).le
    _ = (4*changeCost K L*A*s*Real.sqrt t)*((1+U)^4*Real.exp (-(U/L))) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (jet_flux_decay H.pos hk (sq_nonneg ‖v‖))
        (by positivity : 0 ≤ 4*changeCost K L*A*s*Real.sqrt t)).trans_eq ?_
      unfold jetCost
      ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirectMassOuter -/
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

def outerCost (K L : ℝ) := 4*K*quarticCost L

include H in
theorem jet_outside {V : JetPoint} (hv : ‖V‖ ≤ 2*M^2)
    (hk : 0 < k) (hks : k ≤ s) (hst : s ≤ t) (hx : x ∈ D) (hy : y ∉ D) :
    ‖jetValue q s k (‖y-x‖^2) V‖ ≤
      outerCost K L*s * wallFactor (L*t) (L*k) (slack x) (‖y-x‖^2) := by
  have hs := hk.trans_le hks
  have ht := hs.trans_le hst
  have hc := H.nonneg
  have hp : 0 ≤ jetScale s (‖y-x‖^2) := by unfold jetScale; positivity
  let U := ‖y-x‖^2/(4*k)
  have hu : 0 ≤ U := by unfold U; positivity
  have hd : ‖y-x‖^2 ≤ 4*k*U := le_of_eq (by unfold U;field_simp)
  have hb : slack x^2 ≤ 16*t*U := by
    have hh := mul_le_mul_of_nonneg_right (hks.trans hst) hu
    linarith [outside_distance hy hx]
  rw [jetValue,norm_mul,Real.norm_of_nonneg hp]
  refine (mul_le_mul (jet_scale_bound hk hks (sq_nonneg _)) (H.damped hv hu)
    (norm_nonneg _) (by positivity)).trans ?_
  refine le_trans (b := 4*K*s*((1+U)^4*Real.exp (-(U/L)))) (le_of_eq (by unfold U; ring)) ?_
  refine (mul_le_mul_of_nonneg_left (cross_decay H.pos ht hk hu hd hb)
    (by positivity : 0 ≤ 4*K*s)).trans_eq ?_
  unfold outerCost
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirectMassDisk -/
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

def innerColumn (q : ℂ → ℝ) (u s k : ℝ) (x y : ℂ) :=
  weightedFault q (pathRoot q u) (innerFault (pathRoot q u) s k) y x

def directCost (K L M N : ℝ) := jetCost K L (jetDistance M N)

variable (ho : OpticalBounds (pathRoot q u) M)
variable (hb : ∀ e : ℂ, ‖e‖ ≤ 1 → ∀ z ∈ D, ‖fderiv ℝ (fderiv ℝ (direction (pathRoot q u) e)) z‖ ≤ N)

include H in
theorem direct_nonneg (hm : 0 < M) (hnn : 0 ≤ N) :
    0 ≤ directCost K L M N ∧ 0 ≤ outerCost K L := by
  have hc := H.cost
  have hk := H.nonneg
  unfold directCost outerCost jetCost jetDistance quarticCost
  constructor <;> positivity

include H ho hb in
theorem jet_compare (hu : u ∈ Icc (0:ℝ) 1) (hnn : 0 ≤ N)
    (hk : 0 < k) (hks : k ≤ s) (hst : s ≤ t) (hx : x ∈ D) (y : ℂ) :
    ‖D.indicator (innerColumn q u s k x) y -
       quadraticDensity (line flat q u) q s k x (y-x)‖ ≤
    (directCost K L M N*s*Real.sqrt t + outerCost K L*s*halfGaussian (16*(L*t)) (slack x)) *
      fluxGaussian (4*(L*k)) (‖y-x‖^2) := by
  have hs := hk.trans_le hks
  have hm := ho.pos
  obtain ⟨hc,he⟩ := direct_nonneg H hm hnn
  have hv := ho.reference_norm hu hs hx (y-x)
  rw [jet_reference hs hk,add_mul]
  by_cases hy : y ∈ D
  · rw [indicator_of_mem hy,innerColumn,jet_actual hs]
    exact le_add_of_le_of_nonneg (jet_lipschitz H (ho.actual_norm hu hs hx hy) hv
      (by unfold jetDistance; positivity) (ho.point_distance hb hx hy u s) hk hks hst)
        (by unfold halfGaussian fluxGaussian; positivity)
  rw [indicator_of_notMem hy,zero_sub,norm_neg]
  refine le_add_of_nonneg_of_le (by unfold fluxGaussian; positivity) ?_
  rw [mul_assoc (outerCost K L*s)]
  exact jet_outside H hv hk hks hst hx hy

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirectMassColumn -/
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
variable (ho : OpticalBounds (pathRoot q u) M)
variable (hb : ∀ e : ℂ, ‖e‖ ≤ 1 → ∀ z ∈ D, ‖fderiv ℝ (fderiv ℝ (direction (pathRoot q u) e)) z‖ ≤ N)

theorem shifted_quadratic_int (hk : 0 < k) (σ q : ℂ → ℝ) (x : ℂ) (s : ℝ) :
    Integrable (fun y : ℂ => quadraticDensity σ q s k x (y-x)) := by
  simp_rw [sub_eq_neg_add]
  exact (measurePreserving_add_left volume (-x)).integrable_comp_of_integrable
    (quadratic_density_int hk σ q x s)

include hq in
theorem column_joint (u s k : ℝ) : Continuous (Function.uncurry (innerColumn q u s k)) := by
  have hw : ContDiff ℝ ∞ (pathRoot q u) := metricRoot_smooth (disk_line_smooth hq u)
  exact (weighted_pair_cont hq hw (inner_pair_cont hw s k)).comp continuous_swap

include H ho hb hq in
theorem jet_column (hu : u ∈ Icc (0:ℝ) 1) (hnn : 0 ≤ N)
    (hk : 0 < k) (hks : k ≤ s) (hst : s ≤ t) (hx : x ∈ D) :
    ‖(∫ y in D, innerColumn q u s k x y) -
        ∫ y : ℂ, quadraticDensity (line flat q u) q s k x (y-x)‖ ≤
      (directCost K L M N*s*Real.sqrt t + outerCost K L*s*halfGaussian (16*(L*t)) (slack x)) *
        (4*π*(4*(L*k))) := by
  have hi : IntegrableOn (innerColumn q u s k x) D :=
    disk_int (column_cont (column_joint hq _ _ _) x)
  have hl := H.pos
  have hp : 0 < 4*(L*k) := by positivity
  rw [← integral_indicator measurableSet_ball,
    ← integral_sub (hi.integrable_indicator measurableSet_ball) (shifted_quadratic_int hk _ _ _ _),
    ← gauss_mass hp x, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((gauss_integrable hp x).const_mul _)
    (Eventually.of_forall (jet_compare H ho hb hu hnn hk hks hst hx))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirectMassIntegral -/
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
variable (ho : OpticalBounds (pathRoot q u) M)
variable (hb : ∀ e : ℂ, ‖e‖ ≤ 1 → ∀ z ∈ D, ‖fderiv ℝ (fderiv ℝ (direction (pathRoot q u) e)) z‖ ≤ N)

def columnCost (A B L : ℝ) := L*A + localizedCost B L

theorem column_scaled {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hs : s ∈ Ioo 0 t) (hL : 0 < L) (hB : 0 ≤ B)
    (he : ∀ x ∈ D, ‖f x - g x‖ ≤
      (A*s*Real.sqrt t + B*s*halfGaussian (16*(L*t)) (slack x)) *
        (4*π*(4*(L*fuse (t-s) s)))) :
    ‖fluxScale (t-s) s * (∫ x in D, f x) - fluxScale (t-s) s * (∫ x in D, g x)‖ ≤
      columnCost A B L*(Real.sqrt t/t) := by
  have hp := hs.1
  have ht := hp.trans hs.2
  have ha := sub_pos.mpr hs.2
  have hk := fuse_pos ha hp
  have hc : Continuous (halfGaussian (16*(L*t))) := by unfold halfGaussian;fun_prop
  have hj := continuous_const (y := B*s) |>.mul (hc.comp slack_smooth.continuous)
  have hi := continuous_const (y := A*s*Real.sqrt t) |>.add hj
  let J := 4*π*(4*(L*fuse (t-s) s))
  have hJ : 0 ≤ J := by unfold J; positivity
  have h₀ : 0 ≤ fluxScale (t-s) s := by unfold fluxScale; positivity
  rw [← mul_sub,← integral_sub (disk_int hf) (disk_int hg),norm_mul,Real.norm_of_nonneg h₀]
  have h₁ := norm_integral_le_of_norm_le (disk_int (hi.mul (continuous_const (y := J))))
    (f := fun x => f x - g x) (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact he x hx)
  refine (mul_le_mul_of_nonneg_left h₁ h₀).trans ?_
  rw [integral_mul_const,integral_add (disk_int continuous_const) (disk_int hj),
    integral_const_mul,integral_const_mul (B*s),setIntegral_const,smul_eq_mul,show volume.real D = π by simp [Measure.real,D]]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (wall_slack_integral (mul_pos hL ht))
      (mul_nonneg hB hp.le))) hJ) h₀).trans_eq ?_
  unfold columnCost localizedCost J fuse fluxScale
  rw [sub_add_cancel,Real.sqrt_mul hL.le]
  field_simp
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirectMassUniform -/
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
variable (ho : OpticalBounds (pathRoot q u) M)
variable (hb : ∀ e : ℂ, ‖e‖ ≤ 1 → ∀ z ∈ D, ‖fderiv ℝ (fderiv ℝ (direction (pathRoot q u) e)) z‖ ≤ N)

include hσ hq in
theorem quadratic_column_cont (hk : 0 < k) (hs : 0 < s) :
    Continuous (fun x => ∫ y : ℂ, quadraticDensity σ q s k x (y-x)) := by
  simp_rw [show ∀ y x : ℂ, y-x = -x+y by intro y x;ring]
  simp_rw [integral_add_left_eq_self (μ := volume),quadratic_density_mass hσ hk hs]
  exact continuous_const.mul (hq.continuous.mul (jet_lap_cont hσ))

include hq in
theorem direct_uniform :
    ∃ C : ℝ, ∀ u ∈ Icc (0:ℝ) 1, ∀ t s : ℝ, s ∈ Ioo 0 t →
      let w := metricRoot (line flat q u)
      ‖fluxScale (t-s) s * pairMass (weightedFault q w (innerFault w s (fuse (t-s) s))) -
        innerLeading (line flat q u) q t s‖ ≤ C*(Real.sqrt t/t) := by
  obtain ⟨M,hM⟩ := optical_path_bounds hq (σ := flat) contDiff_const
  obtain ⟨N,hnn,hN⟩ := root_third hq
  obtain ⟨K,L,hG⟩ := jet_gaussian hq M
  refine ⟨columnCost (directCost K L M N) (outerCost K L) L,fun u hu t s hs => ?_⟩
  have hk := fuse_pos (sub_pos.mpr hs.2) hs.1
  have hw := (hM u hu).smooth
  have hf := weighted_pair_cont hq hw (inner_pair_cont hw s (fuse (t-s) s))
  have hc := integral_column_cont (column_joint hq u s (fuse (t-s) s))
    measurableSet_ball (Subset.refl D)
  have hg := quadratic_column_cont hq (disk_line_smooth hq u) hk hs.1
  dsimp only
  rw [pairMass_swap hf]
  exact column_scaled hc hg hs hG.pos (direct_nonneg hG (hM u hu).pos hnn).2
    (fun _ hx => jet_column hq hG (hM u hu) (hN u hu) hu hnn hk
      (fuse_le (sub_pos.mpr hs.2) hs.1) hs.2.le hx)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskAnomalyTerms -/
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

def centerIntegrand (q : ℂ → ℝ) (u t s : ℝ) :=
  bulkTime t s * (wallMean (line flat q u) q - lapMass (line flat q u) q)

theorem center_cont (q : ℂ → ℝ) (u t : ℝ) : Continuous (centerIntegrand q u t) :=
  (bulkTime_cont t).mul continuous_const

theorem center_integral (q : ℂ → ℝ) (u : ℝ) (ht : 0 < t) :
    (∫ s in Ioo 0 t, centerIntegrand q u t s) = expectedCorrection q u := by
  rw [expectedCorrection]
  unfold centerIntegrand
  rw [integral_mul_const,bulkTime_integral ht]
  ring

include hq in
theorem correction_uniform :
    ∃ C : ℝ, ∀ u ∈ Icc (0:ℝ) 1, ∀ t s : ℝ, s ∈ Ioo 0 t →
      ‖correctionIntegrand (line flat q u) q t s - centerIntegrand q u t s‖ ≤
        C*(Real.sqrt t/t) := by
  obtain ⟨A,ha⟩ := direct_uniform hq
  obtain ⟨B,hb⟩ := wall_uniform hq
  obtain ⟨C,hc⟩ := cross_uniform hq
  refine ⟨A+B+C,fun u hu t s hs => ?_⟩
  have hl := disk_line_smooth hq u
  have hd := ha u hu t s hs
  have hw := hb u hu t s hs
  have he := hc u hu t s hs
  dsimp only at hd hw he
  rw [inner_value hl hs] at hd
  rw [correction_split hq hl hs,centerIntegrand,add_mul,add_mul]
  refine le_trans ?_ (add_le_add (add_le_add hd hw) he)
  refine le_trans ?_ ((add_le_add (norm_add_le _ _) le_rfl) : _ ≤ _) 
  refine le_trans ?_ (norm_sub_le _ _)
  exact le_of_eq (congrArg (fun v : ℝ => ‖v‖) (by ring))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskAnomalyEstimate -/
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

include hq
theorem smooth_correction :
    ∃ C : ℝ, ∀ u ∈ Icc (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1,
      ‖firstCorrection (line flat q u) q t - expectedCorrection q u‖ ≤ C*Real.sqrt t := by
  obtain ⟨C,h⟩ := correction_uniform hq
  refine ⟨C,fun u hu t ht => ?_⟩
  have hi : IntegrableOn (centerIntegrand q u t) (Ioo 0 t) :=
    ((center_cont q u t).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have he := correction_integrable hq (disk_line_smooth hq u) ht
  rw [firstCorrection,← center_integral q u ht.1,← integral_sub he hi]
  refine (norm_setIntegral_le_of_norm_le_const (by simp) (h u hu t)).trans_eq ?_
  rw [Real.volume_real_Ioo_of_le ht.1.le,sub_zero,← mul_div_assoc,div_mul_cancel₀ _ ht.1.ne']

theorem integrated_error_bound :
    integratedError q =O[𝓝[>] 0] (fun t : ℝ => t^(1/2:ℝ)) := by
  obtain ⟨C,h⟩ := smooth_correction hq
  apply IsBigO.of_bound C
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  rw [integratedError,← Real.sqrt_eq_rpow,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (norm_setIntegral_le_of_norm_le_const (by simp)
    (fun u hu => h u (Ioc_subset_Icc_self hu) t ht)).trans_eq ?_
  simp [Measure.real]

theorem smooth_disk_expansion (hz : fluxMean q = 0) :
    hasExpansion (diskAverage hq.continuous.continuousOn)
      (areaChange q) (lengthChange q) (constantTerm q) (1/2) :=
  (disk_heat_iff hq hz).mpr (integrated_error_bound hq)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskAnomalyGeneral -/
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

def fullConstant (q : ℂ → ℝ) := fluxMean q/4 + constantTerm q

include hq
theorem full_disk_expansion :
    hasExpansion (diskAverage hq.continuous.continuousOn)
      (areaChange q) (lengthChange q) (fullConstant q) (1/2) := by
  apply (path_correction_iff hq _).mpr
  refine (integrated_error_bound hq).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  rw [integrated_error_eq hq ht,fullConstant]
  ring

theorem full_spectral_det : IsDeterminant q (flatDet * Real.exp (-2*fullConstant q)) := by
  have he := determinant_from_path (σ := flat) continuousOn_const hq.continuous.continuousOn
    (by norm_num : (0:ℝ) < 1/2) (full_disk_expansion hq) flat_determinant
  rwa [show line flat q 1 = q by funext z; simp [line,flat]] at he

theorem full_spectral_unique : ∃! d, IsDeterminant q d :=
  ⟨_,full_spectral_det hq, fun _ hd => hd.unique (full_spectral_det hq)⟩

theorem full_relative : IsRelativeDeterminant q (Real.exp (-2*fullConstant q)) :=
  relative_from_average hq.continuous.continuousOn flat_determinant
    (by norm_num) (full_disk_expansion hq)

theorem full_ratio_unique : ∃! R, IsRelativeDeterminant q R :=
  ⟨_,full_relative hq,fun _ h => h.unique (full_relative hq)⟩

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskAnomalySpectral -/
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

/-- The ratio selected by the spectrum, with the real supremum taken
over a singleton for every smooth conformal factor. -/
def spectralRatio (q : ℂ → ℝ) : ℝ := sSup {R | IsRelativeDeterminant q R}

include hq
theorem spectral_set :
    {R | IsRelativeDeterminant q R} = {Real.exp (-2*fullConstant q)} := by
  ext R
  exact ⟨fun h => IsRelativeDeterminant.unique h (full_relative hq),
    fun h => (mem_singleton_iff.mp h).symm ▸ full_relative hq⟩

theorem spectral_ratio_value : spectralRatio q = Real.exp (-2*fullConstant q) := by
  rw [spectralRatio,spectral_set hq,csSup_singleton]

theorem spectral_ratio_spec : IsRelativeDeterminant q (spectralRatio q) := by
  rw [spectral_ratio_value hq]
  exact full_relative hq

theorem spectral_ratio_log :
    Real.log (spectralRatio q) =
      -dirichlet q/6 - boundaryMean q/3 - fluxMean q/2 := by
  rw [spectral_ratio_value hq,Real.log_exp,fullConstant,constantTerm]
  ring

theorem spectral_ratio_pos : 0 < spectralRatio q := by
  rw [spectral_ratio_value hq]
  exact Real.exp_pos _

theorem smooth_ratio_iff (hz : fluxMean q = 0) (R : ℝ) :
    IsRelativeDeterminant q R ↔ 0 < R ∧ Real.log R = -dirichlet q/6 - boundaryMean q/3 :=
  spectral_ratio_iff hq.continuous.continuousOn flat_heat_expansion (smooth_disk_expansion hq hz) R

omit hq in
theorem spectral_anomaly : PolyakovAlvarez spectralRatio :=
  anomaly_for_spectral_function spectralRatio (fun _ hf _ => spectral_ratio_spec hf)
    flat_heat_expansion (fun _ hf hz => smooth_disk_expansion hf hz)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskAnomalyCutoff -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped ContDiff
variable (B : SmoothBasis) (n k : ℕ) (x y : ℕ → ℝ) (u : ℝ)

theorem spectral_cutoff :
    IsRelativeDeterminant ((interiorCut B n x).val + boundaryCut k y u)
      (spectralRatio ((interiorCut B n x).val + boundaryCut k y u)) :=
  spectral_ratio_spec ((smooth _).add (boundaryCut_smooth _ _ _))

theorem spectral_cutoff_log :
    Real.log (spectralRatio ((interiorCut B n x).val + boundaryCut k y u)) =
      -Gaussian.energy (SequenceLaw.firstModes n x) / 6 -
      Gaussian.energy (SequenceLaw.firstModes k y) / 6 - u / 3 :=
  spectral_anomaly.cutoff_log B n k x y u

theorem spectral_factorization :
    spectralRatio ((interiorCut B n x).val + boundaryCut k y u) =
      spectralRatio (interiorCut B n x).val * spectralRatio (boundaryCut k y 0) * Real.exp (-u/3) :=
  spectral_anomaly.factorization B n k x y u

theorem spectral_diagonal (p q : ℝ) (W : H0) :
    let z := coordinates B W
    diskWeight B spectralRatio p q p q n n W =
      ENNReal.ofReal ((q / p)^(3*n) *
        spectralRatio ((interiorCut B n z.1.1).val + boundaryCut (2*n) z.1.2 z.2) ^
          (3 * (q^2-p^2))) :=
  spectral_anomaly.diagonal B p q n W

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskAnomalyWeighting -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

/-- The three conclusions of Theorem 1.3 on the unit disk, for the
ratio determined by the two Dirichlet spectral series. -/
theorem spectral_disk_weighting (B : SmoothBasis)
    {p q b d : ℝ} (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (hd : 0 < d) :
    Conclusions B q d
      (fun n m => (diskLaw B p b).withDensity (diskWeight B spectralRatio p q b d n m))
      (fun n m => cutoffCentered B n m p q b d) :=
  disk_weighting B spectral_anomaly hp hq hb hd

end DiskDet.Sobolev.DirichletHeat

end
end
