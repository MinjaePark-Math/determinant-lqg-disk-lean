import DiskDet.PairCorrectionAsymptotic

/-! ## KernelPairColumn -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {T : ℝ}

variable {a : ℕ → ℝ → Plain} {b : ℕ → Plain}

variable {r : ℕ → ℝ → Plain} {v : ℕ → Plain}

open HarmonicMass
variable {F G : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))
variable (hg : Continuous (Function.uncurry G))

theorem column_supported (y : ℂ) : ∀ᵐ z ∂volume, z ∉ D → kernelColumn hf y z = 0 := by
  filter_upwards [plane_ae _ (column_cont hf y)] with z hz h
  exact hz.trans (indicator_of_notMem h _)

theorem column_pair_series (y : ℂ) :
    HasSum (fun i => columnCoord hσ hf i y * columnCoord hσ hg i y)
      ⟪kernelColumn hf y,kernelColumn hg y⟫_ℝ := by
  have he : Tendsto (fun S : Finset ℕ =>
      ∑ i ∈ S, ⟪areaMode hσ i,kernelColumn hf y⟫_ℝ • areaMode hσ i)
      atTop (𝓝 (kernelColumn hf y)) := area_expansion hσ _ (column_supported hf y)
  have ht := he.inner (𝕜 := ℝ) (tendsto_const_nhds (x := kernelColumn hg y))
  simp only [sum_inner,real_inner_smul_left] at ht
  exact ht

theorem column_bessel (S : Finset ℕ) (y : ℂ) :
    ∑ i ∈ S, columnCoord hσ hf i y ^ 2 ≤ ‖kernelColumn hf y‖^2 := by
  simpa only [columnCoord,Real.norm_eq_abs,sq_abs] using
    (area_orthonormal hσ).sum_inner_products_le (s := S) (kernelColumn hf y)

theorem column_pair_bound (S : Finset ℕ) (y : ℂ) :
    ‖∑ i ∈ S, columnCoord hσ hf i y * columnCoord hσ hg i y‖ ≤
      ‖kernelColumn hf y‖ * ‖kernelColumn hg y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.norm_eq_abs,sq_abs,mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq S (fun i => columnCoord hσ hf i y)
    (fun i => columnCoord hσ hg i y)).trans (mul_le_mul (column_bessel hσ hf S y)
    (column_bessel hσ hg S y) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## KernelPairIntegral -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {T : ℝ}

variable {a : ℕ → ℝ → Plain} {b : ℕ → Plain}

variable {r : ℕ → ℝ → Plain} {v : ℕ → Plain}

open HarmonicMass
variable {F G : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))
variable (hg : Continuous (Function.uncurry G))

def kernelPair (F G : ℂ → ℂ → ℝ) := ∫ y in D, ∫ x in D, F y x * G y x

theorem kernel_pair_sum :
    HasSum (fun i => ⟪kernelRow hσ hf i,kernelRow hσ hg i⟫_ℝ) (kernelPair F G) := by
  have hc (i : ℕ) : Continuous (fun y => columnCoord hσ hf i y * columnCoord hσ hg i y) :=
    (columnCoord_cont hσ hf i).mul (columnCoord_cont hσ hg i)
  let W := fun S : Finset ℕ => fun y => ∑ i ∈ S, columnCoord hσ hf i y * columnCoord hσ hg i y
  have he : Tendsto (fun S => ∫ y in D, W S y) atTop
      (𝓝 (∫ y in D, ⟪kernelColumn hf y,kernelColumn hg y⟫_ℝ)) :=
    tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun S => (continuous_finset_sum S (fun i _ => hc i)).aestronglyMeasurable)
      (Eventually.of_forall fun S => ae_of_all _ (column_pair_bound hσ hf hg S))
      (disk_int ((kernelColumn_cont hf).norm.mul (kernelColumn_cont hg).norm))
      (ae_of_all _ (column_pair_series hσ hf hg))
  have hx (y : ℂ) : ⟪kernelColumn hf y,kernelColumn hg y⟫_ℝ =
      ∫ x in D, F y x * G y x := plane_inner _ _ (column_cont hf y) (column_cont hg y)
  simp_rw [hx] at he
  refine he.congr' (Eventually.of_forall fun S => ?_)
  unfold W
  rw [integral_finset_sum S (fun i _ => disk_int (hc i))]
  exact Finset.sum_congr rfl fun i _ => (plane_inner _ _ (columnCoord_cont hσ hf i)
    (columnCoord_cont hσ hg i)).symm

theorem kernel_pair_trace :
    pairTrace (kernelRow hσ hf) (kernelRow hσ hg) = kernelPair F G :=
  (kernel_pair_sum hσ hf hg).tsum_eq

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## KernelPairTime -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {T : ℝ}

variable {a : ℕ → ℝ → Plain} {b : ℕ → Plain}

variable {r : ℕ → ℝ → Plain} {v : ℕ → Plain}

theorem quartic_range (ht : 0 < t) :
    (fun s : ℝ => s^4) '' Ioo (0:ℝ) t = Ioo (0:ℝ) (t^4) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨pow_pos hy.1 4,pow_lt_pow_left₀ hy.2 hy.1.le (by decide)⟩
  · intro hx
    have hp := hx.1
    have he : Real.sqrt (Real.sqrt x)^4 = x := by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt hp.le]
    refine ⟨Real.sqrt (Real.sqrt x),⟨by positivity,?_⟩,he⟩
    by_contra! hn
    exact (hx.2.not_ge ((pow_le_pow_left₀ ht.le hn 4).trans_eq he))

theorem quartic_substitution (ht : 0 < t) (g : ℝ → ℝ) :
    (IntegrableOn g (Ioo 0 (t^4)) ↔
      IntegrableOn (fun s => 4*s^3*g (s^4)) (Ioo 0 t)) ∧
    ((∫ u in Ioo 0 (t^4), g u) = ∫ s in Ioo 0 t, 4*s^3*g (s^4)) := by
  have hd (s : ℝ) (_ : s ∈ Ioo 0 t) :
      HasDerivWithinAt (fun s : ℝ => s^4) (4*s^3) (Ioo 0 t) s :=
    (show HasDerivAt (fun s : ℝ => s^4) (4*s^3) s by
      simpa using (hasDerivAt_id' s).pow 4).hasDerivWithinAt
  have hm : MonotoneOn (fun s : ℝ => s^4) (Ioo 0 t) :=
    fun _ hx _ _ h => pow_le_pow_left₀ hx.1.le h 4
  rw [← quartic_range ht]
  exact ⟨integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo hd hm g,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hd hm g⟩

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## KernelPairImage -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable (hs : ContDiff ℝ ∞ σ) (h : OpticalBounds (metricRoot σ) M)
variable (hk : ∀ z ∈ D, ‖q z‖ ≤ K)

local notation "Rσ" => hs.continuous.continuousOn
local notation "Rq" => hq.continuous.continuousOn
local notation "Gσ" => opticalImage (metricRoot σ) q
local notation "Sσ" => optical_slices (metricRoot_smooth hs) hq

local notation "UnitRow" => opticalRow (q := fun _ => 1) contDiff_const hs
local notation "Force" => opticalForce hq hs

def imageFault (σ q : ℂ → ℝ) (t : ℝ) (y x : ℂ) :=
  q y * (rayFault (metricRoot σ) t 0 y x - rayFault (metricRoot σ) t (slack y) y x)

def correctionIntegrand (σ q : ℂ → ℝ) (t s : ℝ) :=
  kernelPair (opticalImage (metricRoot σ) (fun _ => 1) (t-s)) (imageFault σ q s)

def firstCorrection (σ q : ℂ → ℝ) (t : ℝ) :=
   ∫ s in Ioo 0 t, correctionIntegrand σ q t s

theorem pairTrace_scale (u v : ℕ → Plain) (c : ℝ) :
    pairTrace u (fun i => c • v i) = c * pairTrace u v := by
  simp only [pairTrace,real_inner_smul_right,tsum_mul_left]

theorem imagePair_value (hu : t ∈ Ioo (0:ℝ) 1) (hv : s ∈ Ioo (0:ℝ) t) :
    imagePair hq hs t s = 4*s^3 * correctionIntegrand σ q (t^4) (s^4) := by
  have he : kernelResidual 1 σ Gσ (s^4) = imageFault σ q (s^4) := by
    funext y x
    exact optical_residual hs (quartic_time ⟨hv.1,hv.2.trans hu.2⟩) q y x
  let H := optical_slices (metricRoot_smooth hs) (q := fun _ => 1) contDiff_const
  change pairTrace (kernelRow Rσ (H ((residualRoot t s)^4)).continuous)
    (fun i => (4*s^3) • kernelRow Rσ (optical_source_cont hq hs 1 (s^4)) i) = _
  rw [pairTrace_scale,kernel_pair_trace,residualRoot_pow hv,he]
  rfl

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## KernelPairPhysical -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable (hs : ContDiff ℝ ∞ σ) (h : OpticalBounds (metricRoot σ) M)
variable (hk : ∀ z ∈ D, ‖q z‖ ≤ K)

local notation "Rσ" => hs.continuous.continuousOn
local notation "Rq" => hq.continuous.continuousOn
local notation "Gσ" => opticalImage (metricRoot σ) q
local notation "Sσ" => optical_slices (metricRoot_smooth hs) hq

local notation "UnitRow" => opticalRow (q := fun _ => 1) contDiff_const hs
local notation "Force" => opticalForce hq hs

theorem imagePair_change (hu : t ∈ Ioo (0:ℝ) 1) :
    pairCorrection hq hs t = firstCorrection σ q (t^4) := by
  rw [pairCorrection,firstCorrection,(quartic_substitution hu.1 _).2]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hv => imagePair_value hq hs hu hv

theorem fourth_root_time (hu : t ∈ Ioo (0:ℝ) 1) :
    Real.sqrt (Real.sqrt t) ∈ Ioo (0:ℝ) 1 ∧ (Real.sqrt (Real.sqrt t))^4 = t := by
  have hp := hu.1
  have hh {x : ℝ} (hx : 0 ≤ x) (h : x < 1) : Real.sqrt x < 1 := by
    nlinarith [Real.sq_sqrt hx]
  refine ⟨⟨by positivity,hh (by positivity) (hh hp.le hu.2)⟩,?_⟩
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt hp.le]

include hs hq in
theorem correction_integrable (hu : t ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (correctionIntegrand σ q t) (Ioo 0 t) := by
  obtain ⟨M,hM⟩ := optical_bounds_exist (metricRoot_smooth hs) (fun x _ => metricRoot_pos σ x)
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn Rq
  obtain ⟨hv,he⟩ := fourth_root_time hu
  rw [← he]
  apply (quartic_substitution hv.1 _).1.mpr
  refine (imagePair_integrable hq hs hM (fun z hz => hK z (ball_subset_closedBall hz)) hv).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s h'
  exact imagePair_value hq hs hv h'

theorem corrected_physical (hu : t ∈ Ioo (0:ℝ) 1) :
    correctedImage hq hs t = kernelDiagonal (diskImage (inverseWidth σ) q) t -
      firstCorrection σ q t := by
  obtain ⟨hv,he⟩ := fourth_root_time hu
  rw [correctedImage,imagePair_change hq hs hv,he]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## KernelPairDiagonal -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable (hs : ContDiff ℝ ∞ σ) (h : OpticalBounds (metricRoot σ) M)
variable (hk : ∀ z ∈ D, ‖q z‖ ≤ K)

local notation "Rσ" => hs.continuous.continuousOn
local notation "Rq" => hq.continuous.continuousOn
local notation "Gσ" => opticalImage (metricRoot σ) q
local notation "Sσ" => optical_slices (metricRoot_smooth hs) hq

local notation "UnitRow" => opticalRow (q := fun _ => 1) contDiff_const hs
local notation "Force" => opticalForce hq hs

def explicitImage (σ q : ℂ → ℝ) (t : ℝ) :=
  kernelDiagonal (diskImage (inverseWidth σ) q) t - firstCorrection σ q t

include hq hs in
theorem explicit_asymptotic :
    (fun t => localHeat Rσ q t - explicitImage σ q t)
      =O[𝓝[>] 0] (fun t : ℝ => t^(1/2:ℝ)) := by
  refine (corrected_asymptotic hq hs).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  rw [corrected_physical hq hs ht]
  rfl

include hs in
theorem explicit_heat :
    (fun t => heat σ t - explicitImage σ (fun _ => 1) t)
      =O[𝓝[>] 0] (fun t : ℝ => t^(1/2:ℝ)) := by
  refine (corrected_heat hs).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  rw [corrected_physical contDiff_const hs ht]
  rfl

theorem flat_diagonal_error :
    (fun t => heat flat t - ((1/4)/t + (-Real.sqrt π/4)/Real.sqrt t -
      firstCorrection flat (fun _ => 1) t)) =O[𝓝[>] 0] (fun t : ℝ => t^(1/2:ℝ)) := by
  have he : inverseWidth flat = fun _ => 1/4 := by funext x; simp [inverseWidth,flat]
  have ha := explicit_heat (σ := flat) contDiff_const
  unfold explicitImage at ha
  rw [he] at ha
  have hi := flatImage_expansion
  unfold hasExpansion flatImage at hi
  exact (ha.add hi).congr' (Eventually.of_forall fun t => by ring) EventuallyEq.rfl

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskFluxTest -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {g σ : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : ∀ z : ℂ, ‖z‖ = 1 → g z = 0)
variable {s : ℝ}


theorem compact_flux (u : Test) (v : ℂ) :
    (∫ z in D, fderiv ℝ u.val z v) = 0 := by
  have hc := compact u
  have hd : Continuous (fun z => fderiv ℝ u.val z v) :=
    ((smooth u).continuous_fderiv (by simp)).clm_apply continuous_const
  have he : (∫ z, (fun _ : ℂ => (1:ℝ)) z * fderiv ℝ u.val z v) =
      -(∫ z, fderiv ℝ (fun _ : ℂ => (1:ℝ)) z v * u.val z) := by
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    · simp
    · simpa only [one_mul] using hd.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
    · simpa only [one_mul] using (smooth u).continuous.integrable_of_hasCompactSupport hc
    · exact differentiable_const _
    · exact (smooth u).differentiable (by simp)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    simp [fderiv_of_notMem_tsupport ℝ (fun h => hz (inside u h))])]
  simpa using he

theorem eventual_core {z : ℂ} (h : z ∈ D) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), z ∈ core s := by
  have hp := half_pos (slack_pos h)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with s hs
  exact by_contra fun hc => (show s < slack z/2 from hs).not_ge (by linarith [outer_slack hc])

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskFluxDirection -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {g σ : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : ∀ z : ℂ, ‖z‖ = 1 → g z = 0)
variable {s : ℝ}


include hz hg
theorem disk_flux (v : ℂ) : (∫ z in D, fderiv ℝ g z v) = 0 := by
  obtain ⟨K,hK⟩ := jet_derivative hg hz
  let F := fun s : ℝ => fun z => fderiv ℝ (jetAt hg s).val z v
  have hi := disk_int (continuous_const (y := K*‖v‖))
  have hf (s : ℝ) : Continuous (F s) :=
    ((smooth (jetAt hg s)).continuous_fderiv (by simp)).clm_apply continuous_const
  have ht : Tendsto (fun s => ∫ z in D, F s z) (𝓝[>] 0)
      (𝓝 (∫ z in D, fderiv ℝ g z v)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun s => (hf s).aestronglyMeasurable) ?_ hi ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz'
      have hp : 0 < s := hs
      simp only [F,jetAt,dif_pos hp]
      exact ((fderiv ℝ (jetTest hg hp).val z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hK s hp z hz') (norm_nonneg _))
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz'
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin,eventual_core hz'] with s hs hc
      have hp : 0 < s := hs
      simp only [F,jetAt,dif_pos hp,(jet_core hg hp hc).fderiv_eq]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (Eventually.of_forall fun s => (compact_flux (jetAt hg s) v).symm))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskFluxRadial -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {g σ : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : ∀ z : ℂ, ‖z‖ = 1 → g z = 0)
variable {s : ℝ}


include hg in
theorem linear_flux_product (l : ℂ →L[ℝ] ℝ) (v x : ℂ) :
    fderiv ℝ (fun y => l y * g y) x v = l x * fderiv ℝ g x v + g x * l v := by
  have hd := (l.hasFDerivAt (x := x)).mul ((hg.differentiable (by simp) x).hasFDerivAt)
  erw [hd.fderiv]
  simp [smul_eq_mul]

include hg in
theorem radial_flux_split (x : ℂ) :
    fderiv ℝ (fun z => Complex.reCLM z * g z) x 1 +
      fderiv ℝ (fun z => Complex.imCLM z * g z) x Complex.I =
      fderiv ℝ g x x + 2 * g x := by
  rw [linear_flux_product hg,linear_flux_product hg]
  have he : x.re • (1:ℂ) + x.im • Complex.I = x := by
    simp [Complex.real_smul]
  have hh := congrArg (fderiv ℝ g x) he
  simp only [map_add,map_smul,smul_eq_mul] at hh
  simp only [Complex.reCLM_apply,Complex.imCLM_apply,Complex.one_re,Complex.I_im]
  linarith

include hg hz in
theorem radial_flux : (∫ z in D, fderiv ℝ g z z + 2*g z) = 0 := by
  have hc (l : ℂ →L[ℝ] ℝ) : ContDiff ℝ ∞ (fun z => l z * g z) := l.contDiff.mul hg
  have he (l : ℂ →L[ℝ] ℝ) (v : ℂ) :
      IntegrableOn (fun z => fderiv ℝ (fun y => l y * g y) z v) D :=
    disk_int (((hc l).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hf (l : ℂ →L[ℝ] ℝ) := disk_flux (hc l) (fun z h => by rw [hz z h,mul_zero])
  simp_rw [← radial_flux_split hg]
  rw [integral_add (he _ _) (he _ _),hf,hf,zero_add]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskFluxMass -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {g σ : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : ∀ z : ℂ, ‖z‖ = 1 → g z = 0)
variable {s : ℝ}


variable {F G : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))
variable (hG : Continuous (Function.uncurry G))

def pairMass (F : ℂ → ℂ → ℝ) := ∫ y in D, ∫ x in D, F y x

include hf in
theorem pairMass_integrable :
    Integrable (Function.uncurry F) ((volume.restrict D).prod (volume.restrict D)) := by
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact
    ((isCompact_closedBall (0:ℂ) 1).prod (isCompact_closedBall (0:ℂ) 1))).mono_set
      (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)

include hf in
theorem pairMass_swap :
    pairMass F = pairMass (fun y x => F x y) :=
  integral_integral_swap (f := F) (pairMass_integrable hf)

include hf hG in
theorem pairMass_add : pairMass (fun y x => F y x + G y x) = pairMass F + pairMass G := by
  unfold pairMass
  have hp := integral_column_cont hf measurableSet_ball (Subset.refl D)
  have hq := integral_column_cont hG measurableSet_ball (Subset.refl D)
  simp_rw [integral_add (disk_int (column_cont hf _)) (disk_int (column_cont hG _))]
  exact integral_add (disk_int hp) (disk_int hq)

theorem pairMass_mul (A : ℝ) (F : ℂ → ℂ → ℝ) :
    pairMass (fun y x => A * F y x) = A * pairMass F := by
  simp only [pairMass,integral_const_mul]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskFluxShift -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {g σ : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : ∀ z : ℂ, ‖z‖ = 1 → g z = 0)
variable {s : ℝ}


variable {H : ℂ × ℂ → ℝ} (hh : ContDiff ℝ ∞ H)
variable (hb : ∀ y x : ℂ, ‖y‖ = 1 ∨ ‖x‖ = 1 → H (y,x) = 0)

include hh
theorem pair_direction_left (x y v : ℂ) :
    fderiv ℝ (fun z => H (z,x)) y v = fderiv ℝ H (y,x) (v,0) := by
  have h := (hh.differentiable (by simp) (y,x)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).prodMk (hasFDerivAt_const (𝕜 := ℝ) x y))
  erw [h.fderiv]
  simp

theorem pair_direction_right (x y v : ℂ) :
    fderiv ℝ (fun z => H (y,z)) x v = fderiv ℝ H (y,x) (0,v) := by
  have h := (hh.differentiable (by simp) (y,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) y x).prodMk (hasFDerivAt_id x))
  erw [h.fderiv]
  simp

include hb
theorem right_flux (y : ℂ) :
    (∫ x in D, fderiv ℝ H (y,x) (0,y)) = 0 := by
  simp_rw [← pair_direction_right hh]
  exact disk_flux (hh.comp (contDiff_const.prodMk contDiff_id)) (fun z hz => hb y z (.inr hz)) y

theorem left_flux (x : ℂ) :
    (∫ y in D, fderiv ℝ H (y,x) (y,0) + 2*H (y,x)) = 0 := by
  simp_rw [← pair_direction_left hh]
  exact radial_flux (hh.comp (contDiff_id.prodMk contDiff_const)) (fun z hz => hb z x (.inl hz))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskFluxProduct -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000


open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {g σ : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : ∀ z : ℂ, ‖z‖ = 1 → g z = 0)
variable {s : ℝ}


variable {H : ℂ × ℂ → ℝ} (hh : ContDiff ℝ ∞ H)
variable (hb : ∀ y x : ℂ, ‖y‖ = 1 ∨ ‖x‖ = 1 → H (y,x) = 0)

include hh hb in
theorem simultaneous_flux :
    pairMass (fun y x => fderiv ℝ H (y,x) (y,y) + 2*H (y,x)) = 0 := by
  let U := fun y x => fderiv ℝ H (y,x) (y,0) + 2*H (y,x)
  let V := fun y x => fderiv ℝ H (y,x) (0,y)
  have hU : Continuous (Function.uncurry U) :=
    ((hh.continuous_fderiv (by simp)).clm_apply
      (continuous_fst.prodMk continuous_const)).add (continuous_const.mul hh.continuous)
  have hV : Continuous (Function.uncurry V) :=
    (hh.continuous_fderiv (by simp)).clm_apply (continuous_const.prodMk continuous_fst)
  have he : (fun y x => fderiv ℝ H (y,x) (y,y) + 2*H (y,x)) =
      fun y x => U y x + V y x := by
    funext y x
    unfold U V
    rw [add_right_comm, ← map_add]
    simp
  rw [he, pairMass_add hU hV, pairMass_swap hU]
  unfold pairMass U V
  simp_rw [left_flux hh hb, right_flux hh hb, integral_zero, zero_add]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxRayCoordinates -/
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
variable {F G : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry F))
variable (hg : Continuous (Function.uncurry G))
variable (hz : ∀ d, F d 0 = 0) (hd : ∀ d B, HasDerivAt (F d) (G d B) B)

def rayLift (F : ℝ → ℝ → ℝ) (y x : ℂ) := F (‖x-y‖^2) (slack y * slack x)

def fluxCost (y x : ℂ) := 3*slack y*slack x + slack y^2 + slack y*‖x-y‖^2

theorem ray_coords : ContDiff ℝ ∞ (fun p : ℂ × ℂ =>
    (‖p.2-p.1‖^2, slack p.1 * slack p.2)) :=
  (ContDiff.norm_sq ℝ (contDiff_snd.sub contDiff_fst)).prodMk
    ((slack_smooth.comp contDiff_fst).mul (slack_smooth.comp contDiff_snd))

include hf in
theorem rayLift_smooth : ContDiff ℝ ∞ (Function.uncurry (rayLift F)) :=
  hf.comp ray_coords

include hg in
theorem rayLift_cont : Continuous (Function.uncurry (rayLift G)) :=
  hg.comp ray_coords.continuous

include hz in
theorem rayLift_zero (y x : ℂ) (h : ‖y‖ = 1 ∨ ‖x‖ = 1) : rayLift F y x = 0 := by
  rcases h with h|h <;> simp [rayLift,slack,h,hz]

theorem fluxCost_cont : Continuous (Function.uncurry fluxCost) := by
  unfold Function.uncurry fluxCost slack
  fun_prop

theorem slide_deriv (x y : ℂ) : HasDerivAt (fun u : ℝ => x + u • y) y 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxRayDerivative -/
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
variable {F G : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry F))
variable (hg : Continuous (Function.uncurry G))
variable (hz : ∀ d, F d 0 = 0) (hd : ∀ d B, HasDerivAt (F d) (G d B) B)

theorem slide_slack (x y : ℂ) :
    HasDerivAt (fun u : ℝ => slack (x + u • y)) (-(2 * ⟪x,y⟫_ℝ)) 0 := by
  simpa [slack] using ((slide_deriv x y).norm_sq.const_sub (1:ℝ))

theorem slide_product (y x : ℂ) :
    HasDerivAt (fun u : ℝ => slack (y+u • y)*slack (x+u • y))
      (fluxCost y x - 2*slack y - 2*slack x) 0 := by
  have e := (slide_slack y y).mul (slide_slack x y)
  simp only [zero_smul, add_zero, real_inner_self_eq_norm_sq] at e
  convert e using 1
  unfold fluxCost slack
  rw [norm_sub_sq_real]
  ring

include hf hd in
theorem rayLift_direction (y x : ℂ) :
    fderiv ℝ (Function.uncurry (rayLift F)) (y,x) (y,y) =
      rayLift G y x * (fluxCost y x - 2*slack y - 2*slack x) := by
  have e := (slide_deriv y y).prodMk (slide_deriv x y)
  have h := ((rayLift_smooth hf).differentiable (by simp)
    ((fun u : ℝ => (y+u • y,x+u • y)) 0)).hasFDerivAt.comp_hasDerivAt 0 e
  simp only [Function.comp_def, Function.uncurry, rayLift,
    add_sub_add_right_eq_sub, zero_smul, add_zero] at h
  have e' := (hd (‖x-y‖^2) _).comp 0 (slide_product y x)
  simp only [zero_smul, add_zero] at e'
  exact h.unique e'

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxRaySplit -/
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
variable {F G : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry F))
variable (hg : Continuous (Function.uncurry G))
variable (hz : ∀ d, F d 0 = 0) (hd : ∀ d B, HasDerivAt (F d) (G d B) B)

def rayAdjusted (F G : ℝ → ℝ → ℝ) (y x : ℂ) :=
  rayLift F y x / 2 + fluxCost y x * rayLift G y x / 4

include hf hg in
theorem adjusted_cont : Continuous (Function.uncurry (rayAdjusted F G)) :=
  ((rayLift_smooth hf).continuous.div_const 2).add
    ((fluxCost_cont.mul (rayLift_cont hg)).div_const 4)

include hf hg hz hd in
theorem flux_mass :
    pairMass (fun y x => slack y * rayLift G y x) = pairMass (rayAdjusted F G) := by
  let U := fun y x => slack y * rayLift G y x
  let V := fun y x => U x y
  have hu : Continuous (Function.uncurry U) :=
    (slack_smooth.continuous.comp continuous_fst).mul (rayLift_cont hg)
  have hv : Continuous (Function.uncurry V) := by
    have haveSwap := hu.comp (show Continuous (Prod.swap : ℂ × ℂ → ℂ × ℂ) from continuous_swap)
    exact haveSwap
  have eqv (y x : ℂ) : V y x = slack x * rayLift G y x := by
    unfold V U rayLift
    rw [norm_sub_rev, mul_comm (slack x) (slack y)]
  have he := simultaneous_flux (rayLift_smooth hf) (rayLift_zero hz)
  simp_rw [rayLift_direction hf hd] at he
  have e : (fun y x => rayLift G y x * (fluxCost y x - 2*slack y - 2*slack x)
      + 2 * Function.uncurry (rayLift F) (y,x)) =
      fun y x => 4 * rayAdjusted F G y x + (-2) * (U y x + V y x) := by
    funext y x
    rw [eqv]
    unfold Function.uncurry U rayAdjusted
    ring
  rw [e, pairMass_add (F := fun y x => 4 * rayAdjusted F G y x)
      (G := fun y x => (-2) * (U y x + V y x)) (continuous_const.mul (adjusted_cont hf hg))
        (continuous_const.mul (hu.add hv)), pairMass_mul, pairMass_mul, pairMass_add (F := U) (G := V) hu hv] at he
  have hswap : pairMass U = pairMass V := pairMass_swap (F := U) hu
  change pairMass U = _
  linarith

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxRayPrimitive -/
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
variable {F G : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry F))
variable (hg : Continuous (Function.uncurry G))
variable (hz : ∀ d, F d 0 = 0) (hd : ∀ d B, HasDerivAt (F d) (G d B) B)

def fluxGaussian (k d : ℝ) := Real.exp (-(1/(4*k))*d)

def fluxTail (s k d B : ℝ) := 4*k*(1-(d+B)/(4*s)-k/s)*fluxGaussian k B

def fluxPrimitive (s k d B : ℝ) :=
  fluxGaussian k d * ((fluxTail s s d 0 - fluxTail s k d 0) - fluxTail s s d B + fluxTail s k d B)

def fluxDensity (s k d B : ℝ) :=
  fluxGaussian k d * (fluxGaussian s B - fluxGaussian k B) * (1-(d+B)/(4*s))

theorem primitive_smooth (s k : ℝ) : ContDiff ℝ ∞ (Function.uncurry (fluxPrimitive s k)) := by
  unfold Function.uncurry fluxPrimitive fluxTail fluxGaussian
  fun_prop

theorem density_cont (s k : ℝ) : Continuous (Function.uncurry (fluxDensity s k)) := by
  unfold Function.uncurry fluxDensity fluxGaussian
  fun_prop

theorem primitive_zero (s k d : ℝ) : fluxPrimitive s k d 0 = 0 := by
  unfold fluxPrimitive
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxRayTail -/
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
variable {F G : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry F))
variable (hg : Continuous (Function.uncurry G))
variable (hz : ∀ d, F d 0 = 0) (hd : ∀ d B, HasDerivAt (F d) (G d B) B)

theorem tail_deriv (hs : 0 < s) (hk : 0 < k) (d B : ℝ) :
    HasDerivAt (fluxTail s k d) (-(1-(d+B)/(4*s))*fluxGaussian k B) B := by
  have h := hasDerivAt_id' B
  have e := (((((h.const_add d).div_const (4*s)).const_sub 1).sub_const (k/s)).const_mul (4*k)).mul
    (h.const_mul (-(1/(4*k)))).exp
  convert e using 1
  unfold fluxGaussian
  field_simp
  ring

theorem primitive_deriv (hs : 0 < s) (hk : 0 < k) (d B : ℝ) :
    HasDerivAt (fluxPrimitive s k d) (fluxDensity s k d B) B := by
  have e := (((tail_deriv hs hs d B).const_sub (fluxTail s s d 0 - fluxTail s k d 0)).add
    (tail_deriv hs hk d B)).const_mul (fluxGaussian k d)
  convert e using 1
  unfold fluxDensity
  ring

def fluxModel (s k : ℝ) := rayAdjusted (fluxPrimitive s k) (fluxDensity s k)

theorem model_cont (s k : ℝ) : Continuous (Function.uncurry (fluxModel s k)) :=
  adjusted_cont (primitive_smooth s k) (density_cont s k)

theorem model_mass (hs : 0 < s) (hk : 0 < k) :
    pairMass (fun y x => slack y * rayLift (fluxDensity s k) y x) = pairMass (fluxModel s k) :=
  flux_mass (primitive_smooth s k) (density_cont s k) (primitive_zero s k) (primitive_deriv hs hk)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxRayFusion -/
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
variable {F G : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry F))
variable (hg : Continuous (Function.uncurry G))
variable (hz : ∀ d, F d 0 = 0) (hd : ∀ d B, HasDerivAt (F d) (G d B) B)

theorem flat_optical : opticalImage (metricRoot flat) (fun _ => 1) = flatImage := by
  funext t y x
  rw [flatImage_rays]
  simp [opticalImage,opticalRay,metricRoot,flat,opticalPhase,heatRay]

theorem flat_fault (hs : 0 < s) (y x : ℂ) :
    imageFault flat (fun _ => 1) s y x = -slack y * raySpeed s (slack y) y x := by
  have ht : s ∈ Ioo 0 (s+1) := ⟨hs, by linarith⟩
  have e := optical_residual (σ := flat) contDiff_const ht (fun _ => 1) y x
  rw [flat_optical,flatImage_residual ht] at e
  exact e.symm

def fuse (a s : ℝ) := a*s/(a+s)

theorem fuse_pos (ha : 0 < a) (hs : 0 < s) : 0 < fuse a s := by
  unfold fuse
  positivity

theorem fuse_le (ha : 0 < a) (hs : 0 < s) : fuse a s ≤ s := by
  rw [fuse, div_le_iff₀ (by positivity)]
  nlinarith

theorem fuse_product (ha : 0 < a) (hs : 0 < s) (d : ℝ) :
    fluxGaussian a d * fluxGaussian s d = fluxGaussian (fuse a s) d := by
  unfold fluxGaussian fuse
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxRayIdentity -/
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
variable {F G : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry F))
variable (hg : Continuous (Function.uncurry G))
variable (hz : ∀ d, F d 0 = 0) (hd : ∀ d B, HasDerivAt (F d) (G d B) B)

theorem fluxGaussian_add (k d B : ℝ) :
    fluxGaussian k (d+B) = fluxGaussian k d * fluxGaussian k B := by
  rw [fluxGaussian,mul_add,Real.exp_add]
  rfl

def fluxScale (a s : ℝ) := 1 / (16 * π^2 * a * s^2)

theorem flat_product (ha : 0 < a) (hs : 0 < s) (y x : ℂ) :
    flatImage a y x * imageFault flat (fun _ => 1) s y x =
    fluxScale a s * (slack y * rayLift (fluxDensity s (fuse a s)) y x) := by
  rw [flatImage_rays,flat_fault hs]
  unfold raySpeed heatRay rayPhase fluxScale rayLift fluxDensity
  rw [zero_mul,add_zero]
  change (1/(4*π*a) * fluxGaussian a (‖x-y‖^2) -
    1/(4*π*a) * fluxGaussian a (‖x-y‖^2 + slack y*slack x)) *
    (-slack y * (1/(4*π*s) * fluxGaussian s (‖x-y‖^2 + slack y*slack x) * _)) = _
  rw [fluxGaussian_add,fluxGaussian_add,← fuse_product ha hs,← fuse_product ha hs]
  field_simp
  ring

theorem correction_mass (hs : s ∈ Ioo 0 t) :
    correctionIntegrand flat (fun _ => 1) t s =
      fluxScale (t-s) s * pairMass (fluxModel s (fuse (t-s) s)) := by
  have ha := sub_pos.mpr hs.2
  rw [correctionIntegrand,flat_optical,← model_mass hs.1 (fuse_pos ha hs.1)]
  unfold kernelPair pairMass
  simp_rw [flat_product ha hs.1, integral_const_mul]

end DiskDet.Sobolev.DirichletHeat

end
end
