import DiskDet.RadialCircleChaos
import DiskDet.HarmonicTransport
import DiskDet.HalfPlane
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.MeasureTheory.Measure.Haar.Basic
import DiskDet.UniformEmbedding
import DiskDet.MobiusChart

/-! ## RadialBarrier -/
section
/-! # Barrier estimates for the single-mark obstruction above the L² regime

These estimates involve the actual interior evaluations of the common
Gaussian series. At an intermediate time n we retain points whose
coarse value is at most 2n. The one-point loss has a summable upper
bound. The two-point exponent after truncation is strictly less than
one throughout 0 < a < 2.
-/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
open UniformEmbedding RadialPairMoment

theorem exp_linear {ι : Type*} [Fintype ι] (c : ι → ℝ) (z : ι → ℂ)
    (hz : ∀ i, ‖z i‖ < 1) (d : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp ((∑ i, c i * field x (z i)) + d)) ∂Pstd) =
      ENNReal.ofReal (Real.exp ((∑ i, ∑ k, c i * c k * K (z i) (z k))/2 + d)) := by
  let X := fun x => ∑ i, c i * field x (z i)
  have h := field_linear_gaussian Finset.univ c z (fun i _ => hz i)
  have hv := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (0 : ℝ)))
    (linear_variance Finset.univ c z (fun i _ => hz i)).tendsto_sum_nat
    (fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have he : mgf X Pstd 1 = Real.exp ((∑ i, ∑ k, c i * c k * K (z i) (z k))/2) := by
    simpa only [Real.coe_toNNReal _ hv,one_pow,one_mul,mul_one,zero_mul,zero_add]
      using mgf_gaussianReal h (t := 1)
  have hi : Integrable (fun x => Real.exp (1 * X x)) Pstd :=
    mgf_pos_iff.mp (he.symm ▸ Real.exp_pos _)
  simp only [one_mul] at hi
  simp only [Real.exp_add]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.mul_const (Real.exp d))
    (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
    integral_mul_const,← he]
  simp only [mgf,X,one_mul]

theorem exp_three {z w v : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hv : ‖v‖ < 1)
    (a b c d : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a * field x z + b * field x w + c * field x v + d))
      ∂Pstd) =
      ENNReal.ofReal (Real.exp (a^2 * K z z / 2 + b^2 * K w w / 2 + c^2 * K v v / 2 +
        a*b*K z w + a*c*K z v + b*c*K w v + d)) := by
  have h := exp_linear ![a,b,c] ![z,w,v] (by
    intro i
    fin_cases i <;> simp [hz,hw,hv]) d
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,kernel_symm z w,kernel_symm z v,kernel_symm w v]
    at h
  simp_rw [add_assoc (a * field _ z) (b * field _ w)]
  exact h.trans (by congr 2; ring)

def pointWeight (a : ℝ) (z : ℂ) (x : ℕ → ℝ) :=
  weight a (K z z / 2) (field x z)

def lossRate (a : ℝ) := ((2-a)/2)^2

def pairRate (a : ℝ) := a - a^2/4

theorem rates {a : ℝ} (ha : 0 < a) (hu : a < 2) :
    0 < lossRate a ∧ 0 < pairRate a ∧ pairRate a < 1 ∧ pairRate a + lossRate a = 1 := by
  unfold lossRate pairRate
  have hp := sq_pos_of_pos (show 0 < (2-a)/2 by linarith)
  exact ⟨hp,by nlinarith,by nlinarith,by ring⟩

theorem barrier_loss {z v : ℂ} (hz : ‖z‖ < 1) (hv : ‖v‖ < 1)
    {a : ℝ} (ha : 0 < a) (hu : a < 2)
    {n D : ℝ} (hn : K v v = 2*n) (hk : K z v ≤ 2*n + D) :
    (∫⁻ x, if 2*n < field x v then ENNReal.ofReal (pointWeight a z x) else 0 ∂Pstd) ≤
      ENNReal.ofReal (Real.exp (-lossRate a * n + a*(2-a)/4*D)) := by
  let c := (2-a)/2
  have hc : 0 < c := half_pos (sub_pos.mpr hu)
  let d := -(a^2*K z z/8) - c*(2*n)
  refine le_trans ?_ ((exp_three hz hz hv (a/2) 0 c d).le.trans ?_)
  · apply lintegral_mono
    intro x
    dsimp only
    split
    · rename_i h
      apply ENNReal.ofReal_le_ofReal
      rw [pointWeight,weight,Real.exp_le_exp]
      unfold d
      linarith [mul_le_mul_of_nonneg_left h.le hc.le]
    · exact zero_le _
  · apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [hn]
    have h := mul_le_mul_of_nonneg_left hk (show 0 ≤ a/2*c by positivity)
    dsimp only [d,c,lossRate] at *
    linarith

theorem barrier_pair {z w v : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hv : ‖v‖ < 1)
    {a : ℝ} (ha : 0 < a) {n D : ℝ}
    (hn : K v v = 2*n) (hp : K z w ≤ 2*n + D)
    (hk : 2*n - D ≤ K z v) (hl : 2*n - D ≤ K w v) :
    (∫⁻ x, if field x v ≤ 2*n then
      ENNReal.ofReal (pointWeight a z x * pointWeight a w x) else 0 ∂Pstd) ≤
      ENNReal.ofReal (Real.exp (pairRate a * n + 3*a^2/4*D)) := by
  let d := -(a^2*(K z z + K w w)/8) + a*n
  refine le_trans ?_ ((exp_three hz hw hv (a/2) (a/2) (-(a/2)) d).le.trans ?_)
  · apply lintegral_mono
    intro x
    dsimp only
    split
    · rename_i h
      apply ENNReal.ofReal_le_ofReal
      rw [pointWeight,pointWeight,weight,weight,← Real.exp_add,Real.exp_le_exp]
      unfold d
      linarith [mul_le_mul_of_nonneg_left h ha.le]
    · exact zero_le _
  · apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [hn]
    unfold d pairRate
    linarith [mul_le_mul_of_nonneg_left hp (sq_nonneg a),
      mul_le_mul_of_nonneg_left hk (sq_nonneg a),mul_le_mul_of_nonneg_left hl (sq_nonneg a)]
end DiskDet.TripleAction

end
end

/-! ## BarrierScales -/
section
/-! # Covariance at the last common logarithmic scale -/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1

def radiusAt (n : ℕ) := Real.sqrt (1 - Real.exp (-(n:ℝ)))
theorem r_nonneg (n : ℕ) : 0 ≤ radiusAt n := Real.sqrt_nonneg _
theorem r_time (n : ℕ) : 1 - radiusAt n ^ 2 = Real.exp (-(n:ℝ)) := by
  have h : Real.exp (-(n:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
  rw [radiusAt,Real.sq_sqrt (sub_nonneg.mpr h)]
  ring
theorem r_lt (n : ℕ) : radiusAt n < 1 := by
  nlinarith [r_time n,Real.exp_pos (-(n:ℝ))]
theorem r_pos {n : ℕ} (hn : 0 < n) : 0 < radiusAt n :=
  Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by simp [hn])))
theorem r_mono {m n : ℕ} (h : m ≤ n) : radiusAt m ≤ radiusAt n :=
  Real.sqrt_le_sqrt (sub_le_sub_left (Real.exp_le_exp.mpr (by simpa)) _)

def pt (n : ℕ) (z : Boundary) := (radiusAt n : ℂ) * z.val
theorem pt_lt (n : ℕ) (z : Boundary) : ‖pt n z‖ < 1 :=
  (radial_norm (r_nonneg n) z).trans_lt (r_lt n)

theorem pt_diag (n : ℕ) (z : Boundary) : K (pt n z) (pt n z) = 2*n := by
  rw [diagonal (pt_lt n z),pt,radial_norm (r_nonneg n) z,r_time,Real.log_exp]
  ring

def gap (n m : ℕ) (z w : Boundary) :=
  ‖w.val - ((radiusAt n * radiusAt m : ℝ) : ℂ) * z.val‖

theorem kernel_gap (n m : ℕ) (z w : Boundary) :
    K (pt n z) (pt m w) = -2 * Real.log (gap n m z w) := by rw [K,pt,pt,chord]; rfl

theorem gap_low (n m : ℕ) (z w : Boundary) :
    1 - radiusAt n * radiusAt m ≤ gap n m z w := by
  have h := norm_sub_norm_le w.val (((radiusAt n * radiusAt m : ℝ) : ℂ) * z.val)
  rwa [w.property,norm_mul,z.property,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (r_nonneg n) (r_nonneg m))] at h

theorem gap_upper (n m : ℕ) (z w : Boundary) :
    gap n m z w ≤ ‖w.val-z.val‖ + (1 - radiusAt n * radiusAt m) := by
  have h := dist_triangle w.val z.val (((radiusAt n * radiusAt m : ℝ) : ℂ) * z.val)
  have hi : radiusAt n * radiusAt m ≤ 1 :=
    mul_le_one₀ (r_lt n).le (r_nonneg m) (r_lt m).le
  simp only [dist_eq_norm] at h
  rw [← one_sub_mul,← Complex.ofReal_one, ← Complex.ofReal_sub,norm_mul,z.property,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hi)] at h
  exact h

theorem gap_lower_time (n m : ℕ) (z w : Boundary) :
    Real.exp (-(m:ℝ)) / 2 ≤ gap n m z w := by
  have h := mul_le_of_le_one_left (r_nonneg m) (r_lt n).le
  rw [← r_time]
  linarith [gap_low n m z w,sq_nonneg (1 - radiusAt m)]

theorem K_le_time (n m : ℕ) (z w : Boundary) :
    K (pt n z) (pt m w) ≤ 2*m + 4 := by
  have h := Real.log_le_log (half_pos (Real.exp_pos _)) (gap_lower_time n m z w)
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp] at h
  rw [kernel_gap]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem K_ge_time {n m : ℕ} (hm : m ≤ n) (z w : Boundary)
    (hzw : ‖w.val-z.val‖ ≤ Real.exp (-(m:ℝ))) :
    2*m - 4 ≤ K (pt n z) (pt m w) := by
  have hi := mul_le_mul_of_nonneg_right (r_mono hm) (r_nonneg m)
  have hu : gap n m z w ≤ 2 * Real.exp (-(m:ℝ)) := by
    nlinarith [gap_upper n m z w,r_time m]
  have h := Real.log_le_log ((half_pos (Real.exp_pos _)).trans_le (gap_lower_time n m z w)) hu
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at h
  rw [kernel_gap]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem common_time {N n : ℕ} (hn : N ≤ n) (z w : Boundary) (h : w ≠ z) (hdN : ‖w.val-z.val‖ ≤ Real.exp (-(N:ℝ))) :
    ∃ m : ℕ, N ≤ m ∧ m ≤ n ∧ (m:ℝ) ≤ -Real.log ‖w.val-z.val‖ ∧
      ‖w.val-z.val‖ ≤ Real.exp (-(m:ℝ)) ∧ K (pt n z) (pt n w) ≤ 2*m + 4 := by
  have hd := norm_sub_pos_iff.mpr (mt Subtype.ext h)
  have hsmall := hdN.trans (Real.exp_le_one_iff.mpr (by simp))
  let s := -Real.log ‖w.val-z.val‖
  let m := min n ⌊s⌋₊
  have hm : (m:ℝ) ≤ s := (Nat.cast_le.mpr (min_le_right _ _)).trans
    (Nat.floor_le (neg_nonneg.mpr (Real.log_nonpos hd.le hsmall)))
  have hh := Real.log_le_log hd hdN
  rw [Real.log_exp] at hh
  have hN : N ≤ m := le_min hn (Nat.le_floor (by unfold s; linarith))
  refine ⟨m,hN,min_le_left _ _,hm,(Real.log_le_iff_le_exp hd).mp (by dsimp [s] at hm; linarith),?_⟩
  by_cases he : n ≤ ⌊s⌋₊
  · rw [show m = n from min_eq_left he]
    exact K_le_time n n z w
  rw [show m = ⌊s⌋₊ from min_eq_right (le_of_not_ge he)]
  have h' := Real.log_le_log (half_pos hd)
    (chord_bound (mul_nonneg (r_nonneg n) (r_nonneg n)) z w)
  rw [Real.log_div hd.ne' (by norm_num)] at h'
  have hl := Nat.lt_floor_add_one s
  rw [kernel_gap]
  unfold gap
  dsimp only [s] at hl ⊢
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
end DiskDet.TripleAction

end
end

/-! ## TruncatedKernel -/
section
/-! # Truncated radial densities and the uniform near-diagonal estimate -/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 190000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local instance prob0 : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

def level (n : ℕ) (x : Ω) (z : B) := radial (radiusAt n) x z
def Wt (a : ℝ) (n : ℕ) (x : Ω) (z : B) := ENNReal.ofReal (weight a n (level n x z))
def safe (N n : ℕ) (x : Ω) (z : B) := ∀ j : ℕ, N ≤ j → j ≤ n → level j x z ≤ 2*j

open Classical in
def truncW (a : ℝ) (N n : ℕ) (x : Ω) (z : B) :=
  if safe N n x z then Wt a n x z else 0

theorem wt_meas (a : ℝ) (n : ℕ) : Measurable (Function.uncurry (Wt a n)) := by
  have h : Measurable (fun x : Ω × B => level n x.1 x.2) := radial_measurable _
  unfold Function.uncurry Wt weight
  fun_prop

theorem trunc_meas (a : ℝ) (N n : ℕ) : Measurable (Function.uncurry (truncW a N n)) := by
  classical
  have hs : MeasurableSet {x : Ω × B | safe N n x.1 x.2} := by
    simp only [safe,setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter
      fun _ => measurableSet_le (radial_measurable _) measurable_const
  exact Measurable.ite hs (wt_meas _ _) measurable_const

theorem trunc_le (a : ℝ) (N n : ℕ) (x : Ω) (z : B) :
    truncW a N n x z ≤ Wt a n x z := by unfold truncW; split <;> simp

theorem level_eq (n : ℕ) (z : B) {x : Ω} (hx : x ∉ exceptional) :
    level n x z = field x (pt n z) := radial_eq hx ⟨r_nonneg n,r_lt n⟩ z

theorem wt_eq (a : ℝ) (n : ℕ) (z : B) {x : Ω} (hx : x ∉ exceptional) :
    Wt a n x z = ENNReal.ofReal (pointWeight a (pt n z) x) := by
  rw [Wt,level_eq n z hx,pointWeight,pt_diag,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem level_law (n : ℕ) (z : B) :
    (Pstd).map (fun x => level n x z) = gaussianReal 0 (2*(n:ℝ)).toNNReal := by
  rw [Measure.map_congr (show (fun x => level n x z) =ᵐ[Pstd] (fun x => field x (pt n z))
    from regular_ae.mono fun x h => level_eq n z h),field_gaussian (pt_lt n z),pt_diag]

theorem mean_Wt (a : ℝ) (n : ℕ) (z : B) : (∫⁻ x, Wt a n x z ∂Pstd) = 1 :=
  mean_weight (Nat.cast_nonneg _) (level_law n z) a

def loss (a : ℝ) (j : ℕ) := ENNReal.ofReal (Real.exp (-lossRate a * j + a*(2-a)/4*4))

theorem slice_meas {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {F : X → Y → Z} (h : Measurable (Function.uncurry F)) (z : Y) :
    Measurable (fun x => F x z) := h.comp measurable_prodMk_right

theorem mean_trunc {a : ℝ} (ha : 0 < a) (hu : a < 2) (N n : ℕ) (z : B) :
    1 ≤ (∫⁻ x, truncW a N n x z ∂Pstd) + ∑' j : ℕ, loss a (j+N) := by
  classical
  let f := fun (j : ℕ) (x : Ω) => if 2*((j+N:ℕ):ℝ) < level (j+N) x z then Wt a n x z else 0
  have hf (j) : Measurable (f j) := by
    have hm : Measurable (fun x => level (j+N) x z) :=
      (radial_measurable _).comp measurable_prodMk_right
    have hw : Measurable (fun x => Wt a n x z) :=
      slice_meas (wt_meas a n) z
    exact Measurable.ite (measurableSet_lt (measurable_const (a := 2*((j+N:ℕ):ℝ))) hm)
      hw measurable_const
  have ht : Measurable (fun x => truncW a N n x z) :=
    slice_meas (trunc_meas a N n) z
  rw [← mean_Wt a n z]
  calc
    _ ≤ ∫⁻ x, truncW a N n x z + ∑' j, f j x ∂Pstd := by
      apply lintegral_mono
      intro x
      change Wt a n x z ≤ truncW a N n x z + ∑' j, f j x
      by_cases h : safe N n x z
      · rw [truncW,if_pos h]; exact le_self_add
      unfold safe at h
      push Not at h
      obtain ⟨j,hj,_,hh⟩ := h
      have e : f (j-N) x = Wt a n x z := by
        unfold f
        rw [Nat.sub_add_cancel hj,if_pos hh]
      exact le_add_left (e.symm.le.trans (ENNReal.le_tsum (f := fun i => f i x) (j-N)))
    _ ≤ _ := by
      rw [lintegral_add_left ht,lintegral_tsum (fun i => (hf i).aemeasurable)]
      apply add_le_add le_rfl
      apply ENNReal.tsum_le_tsum
      intro j
      refine le_trans ?_ (barrier_loss (pt_lt n z) (pt_lt (j+N) z) ha hu
        (pt_diag _ _) (K_le_time _ _ _ _))
      apply lintegral_mono_ae
      filter_upwards [regular_ae] with x hx
      dsimp only [f]
      rw [level_eq _ _ hx,wt_eq _ _ _ hx]

def major (a : ℝ) (p : B × B) :=
  Real.exp (3*a^2) * kernel (Real.sqrt (2*pairRate a)) 1 p

theorem major_integrable {a : ℝ} (ha : 0 < a) (hu : a < 2) :
    Integrable (major a) (mCircle.prod mCircle) := by
  obtain ⟨_,hp,hl,_⟩ := rates ha hu
  exact (circle_energy (a := Real.sqrt (2*pairRate a)) (by
    rw [Real.sq_sqrt (by positivity)]; linarith)).const_mul _

theorem pair_trunc {a : ℝ} (ha : 0 < a) (hu : a < 2) {N n : ℕ} (hn : N ≤ n)
    (z w : B) (h : w ≠ z) (hd : ‖w.val-z.val‖ ≤ Real.exp (-(N:ℝ))) :
    (∫⁻ x, truncW a N n x z * truncW a N n x w ∂Pstd) ≤ ENNReal.ofReal (major a (z,w)) := by
  obtain ⟨m,hN,hm,hl,hs,hp⟩ := common_time hn z w h hd
  have H := barrier_pair (pt_lt n z) (pt_lt n w) (pt_lt m z) ha (pt_diag m z) hp
    (K_ge_time hm z z (by simp [(Real.exp_pos _).le]))
    (K_ge_time hm w z (by rw [norm_sub_rev]; exact hs))
  refine le_trans ?_ (H.trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [regular_ae] with x hx
    by_cases hh : safe N n x z
    · have hk := hh m hN hm
      rw [level_eq _ _ hx] at hk
      rw [if_pos hk,ENNReal.ofReal_mul (show 0 ≤ pointWeight a (pt n z) x from (Real.exp_pos _).le),
        ← wt_eq a n z hx,← wt_eq a n w hx]
      exact mul_le_mul' (trunc_le _ _ _ _ _) (trunc_le _ _ _ _ _)
    · rw [truncW,if_neg hh,zero_mul]; exact zero_le _
  · have hpos := (rates ha hu).2.1
    apply ENNReal.ofReal_le_ofReal
    simp only [major,kernel,Complex.ofReal_one,one_mul,← Real.exp_add,Real.exp_le_exp,
      Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2*pairRate a)]
    linarith [mul_le_mul_of_nonneg_left hl hpos.le]
end DiskDet.TripleAction

end
end

/-! ## BarrierTail -/
section
/-! # The vanishing first-moment loss and near-diagonal energy -/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local instance bCount : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

def tailLoss (a : ℝ) (N : ℕ) := ∑' j : ℕ, loss a (j + N)

theorem tail_zero {a : ℝ} (ha : 0 < a) (hu : a < 2) :
    Tendsto (tailLoss a) atTop (𝓝 0) := by
  have hs : Summable (fun n : ℕ => Real.exp (-lossRate a * n + a*(2-a)/4*4)) := by
    have h := summable_geometric_of_lt_one (Real.exp_pos (-lossRate a)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (rates ha hu).1))
    simpa only [Real.exp_add,mul_comm (-lossRate a),Real.exp_nat_mul] using
      h.mul_right (Real.exp (a*(2-a)/4*4))
  exact ENNReal.tendsto_sum_nat_add (loss a) hs.tsum_ofReal_ne_top

def closePair (N : ℕ) (p : B × B) := ‖p.2.val - p.1.val‖ ≤ Real.exp (-(N:ℝ))

theorem close_meas (N : ℕ) : MeasurableSet {p | closePair N p} :=
  (isClosed_le (by fun_prop : Continuous (fun p : B × B => ‖p.2.val - p.1.val‖))
    continuous_const).measurableSet

def nearKernel (a : ℝ) (N : ℕ) (p : B × B) : ℝ≥0∞ :=
  if ‖p.2.val - p.1.val‖ ≤ Real.exp (-(N:ℝ)) then ENNReal.ofReal (major a p) else 0

theorem near_meas (a : ℝ) (N : ℕ) : Measurable (nearKernel a N) :=
  Measurable.ite (close_meas N) (Measurable.ennreal_ofReal
    (measurable_const.mul (measurable_kernel _ _))) measurable_const

def energy (a : ℝ) (N : ℕ) := ∫⁻ p, nearKernel a N p ∂mCircle.prod mCircle

theorem energy_zero {a : ℝ} (ha : 0 < a) (hu : a < 2) :
    Tendsto (energy a) atTop (𝓝 0) := by
  have hi := major_integrable ha hu
  have hf : (∫⁻ p, ENNReal.ofReal (major a p) ∂mCircle.prod mCircle) ≠ ∞ :=
    ne_of_lt ((lintegral_ofReal_le_lintegral_enorm _).trans_lt hi.hasFiniteIntegral)
  have ht : Tendsto (fun N : ℕ => Real.exp (-(N:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have h := tendsto_lintegral_of_dominated_convergence (μ := mCircle.prod mCircle)
    (f := fun _ => 0) (fun p => ENNReal.ofReal (major a p)) (near_meas a)
    (fun N => ae_of_all _ fun p => by unfold nearKernel; split <;> simp) hf
  rw [lintegral_zero] at h
  apply h
  filter_upwards [offDiagonal mCircle] with p hp
  have h0 : 0 < ‖p.2.val - p.1.val‖ := norm_sub_pos_iff.mpr (mt Subtype.ext hp)
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually (gt_mem_nhds h0)] with n hn
  rw [nearKernel,if_neg (not_le.mpr hn)]
end DiskDet.TripleAction

end
end

/-! ## HarmonicPointLaw -/
section
/-! # Conformal invariance of the harmonic field with its infinite constant

The equality here is a measure identity on any finite list of actual
interior values. It includes the log derivative of the automorphism.
-/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel TwoCharge
set_option maxHeartbeats 1000000
local notation "Pstd" => Loops.coordinateLaw 1

variable {u a : ℂ} {ι : Type*} [Fintype ι]

theorem gaussian_transport (hu : ‖u‖ = 1) (ha : ‖a‖ < 1)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ < 1) :
    HalfPlane.GaussianPair Pstd (fun x i => pullback u a x (z i))
      (fun x => field x (automorphism u a 0)) (fun i => K (z i) a) (K a a) := by
  classical
  intro L
  let e := fun i : ι => fun k : ι => if i = k then (1 : ℝ) else 0
  let b := fun i => L (e i)
  have he (v : ι → ℝ) : L v = ∑ i, b i * v i := by
    have hv : ∑ i, v i • e i = v := by
      funext k
      simp [Finset.sum_apply,e,mul_ite]
    have hs := congrArg L hv
    rw [map_sum] at hs
    simpa only [b,map_smul,smul_eq_mul,mul_comm] using hs.symm
  refine ⟨∑ i, ∑ j, b i * b j * K (z i) (z j),?_⟩
  intro t s
  let c : ι ⊕ Unit → ℝ := Sum.elim (fun i => t*b i) (fun _ => -s)
  let w : ι ⊕ Unit → ℂ := Sum.elim z (fun _ => a)
  have hw : ∀ i, ‖w i‖ < 1 := by
    rintro (i|i)
    · exact hz i
    · exact ha
  let v := ∑ i, ∑ k, c i * c k * K (w i) (w k)
  have hv : 0 ≤ v :=
    ge_of_tendsto (linear_variance Finset.univ c w (fun i _ => hw i)).tendsto_sum_nat
      (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨v.toNNReal,?_,?_⟩
  · simp_rw [he,Finset.mul_sum,← mul_assoc]
    rw [pullback_joint_linear_law hu ha (fun i => t * b i) z hz s]
    simpa only [v,c,w,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
      neg_mul,sub_eq_add_neg] using field_linear_gaussian Finset.univ c w (fun i _ => hw i)
  · have hsym (i : ι) : K a (z i) = K (z i) a := by
      rw [← field_product ha (hz i),← field_product (hz i) ha]
      simp_rw [mul_comm (field _ a)]
    rw [Real.coe_toNNReal _ hv,he]
    simp only [v,c,w,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
      hsym,Finset.sum_add_distrib,Finset.mul_sum]
    have h₁ : (∑ i, ∑ j, t * b i * (t * b j) * K (z i) (z j)) =
        ∑ i, ∑ j, t ^ 2 * (b i * b j * K (z i) (z j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h₁]
    have h₂ (i : ι) : t * b i * -s * K (z i) a + -s * (t * b i) * K (z i) a =
        -(2 * t * s * (b i * K (z i) a)) := by ring
    have h₃ := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = _) (fun i _ => h₂ i)
    rw [Finset.sum_add_distrib,Finset.sum_neg_distrib] at h₃
    linear_combination h₃

local instance prob_std : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

theorem transport_infinite (hu : ‖u‖ = 1) (ha : ‖a‖ < 1)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ < 1) {q : ℝ} (hq : 0 < q) :
    ((Pstd).prod (constantLaw q)).map (fun p i =>
      field p.1 (automorphism u a (z i)) / q + p.2 +
        Real.log ‖deriv (automorphism u a) (z i)‖) =
    ((Pstd).prod (constantLaw q)).map (fun p i => field p.1 (z i) / q + p.2) := by
  let X := fun x i => pullback u a x (z i)
  let Y := fun x => field x (automorphism u a 0)
  let R := fun i => K (z i) a
  let Z := fun x i => field x (z i)
  have hy : AEMeasurable Y Pstd :=
    (point_memLp (automorphism_interior hu ha (by simp : ‖(0 : ℂ)‖ < 1))).aemeasurable
  have hx : AEMeasurable X Pstd := aemeasurable_pi_lambda _ fun i =>
    (point_memLp (automorphism_interior hu ha (hz i))).aemeasurable.sub hy
  have hz' : AEMeasurable Z Pstd :=
    aemeasurable_pi_lambda _ fun i => (point_memLp (hz i)).aemeasurable
  have hg : HalfPlane.GaussianPair Pstd (hx.mk X) (hy.mk Y) R (K a a) := by
    intro L
    obtain ⟨U,h⟩ := gaussian_transport hu ha z hz L
    refine ⟨U,fun t s => ?_⟩
    obtain ⟨v,he,hv⟩ := h t s
    refine ⟨v,Eq.trans (Measure.map_congr ?_) he,hv⟩
    filter_upwards [hx.ae_eq_mk,hy.ae_eq_mk] with x h₁ h₂
    rw [← h₁,← h₂]
  have h := HalfPlane.invariance_of_covariance hq (r := -(K a a / 2)) (by ring)
    hx.measurable_mk hy.measurable_mk hg (fun _ => 1)
  refine Eq.trans (Measure.map_congr ?_) (h.trans ?_)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx.ae_eq_mk,
      Measure.quasiMeasurePreserving_fst.ae hy.ae_eq_mk] with p h₁ h₂
    funext i
    rw [← h₁,← h₂,log_derivative_automorphism hu ha (hz i)]
    simp only [X,Y,R,pullback,Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  · let k : (ι → ℝ) → (ι → ℝ) := fun v => q⁻¹ • v
    have hk : Measurable k := measurable_const.smul measurable_id
    have he : (Pstd).map (fun x => q⁻¹ • hx.mk X x) =
        (Pstd).map (fun x => q⁻¹ • hz'.mk Z x) := by
      change (Pstd).map (k ∘ hx.mk X) = (Pstd).map (k ∘ hz'.mk Z)
      rw [← Measure.map_map hk hx.measurable_mk,← Measure.map_map hk hz'.measurable_mk,
        ← Measure.map_congr hx.ae_eq_mk,← Measure.map_congr hz'.ae_eq_mk,
        show (Pstd).map X = (Pstd).map Z from pullback_law hu ha z hz]
    have hm : Measurable (fun x => q⁻¹ • hz'.mk Z x) := hk.comp hz'.measurable_mk
    have hp := Measure.map_prod_map Pstd (constantLaw q) hm measurable_id
    rw [Measure.map_id] at hp
    rw [he,FullField.law,show FullField.constantMeasure (q^2) = constantLaw q from rfl,
      hp,Measure.map_map (by fun_prop) (hm.prodMap measurable_id)]
    apply Measure.map_congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz'.ae_eq_mk] with p he
    funext i
    change q⁻¹ * hz'.mk Z p.1 i + p.2 * 1 = field p.1 (z i) / q + p.2
    rw [← he,mul_one,div_eq_inv_mul]
end DiskDet.TripleAction

end
end

/-! ## DiskChartGroup -/
section
/-! # Composition and orientation in the three-point chart

Recenter a fractional-linear map at an arbitrary boundary point. Its
Cayley differences are proportional. Evaluating at zero in the disk
determines the sign without choosing a branch of the argument.

The normalization maps give group coordinates for any reference triple.
The theorem classify proves completeness and uniqueness on the open disk
by the Schwarz lemma. closedAction_embedding identifies the topology on
these coordinates, and log_cocycle checks the deterministic term in the
Liouville pullback. The group structure groupAt is used only locally.
-/

open Complex Set Filter Topology
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart
set_option maxHeartbeats 800000

def Inside (z : ℂ) := ‖z‖ ≤ 1

structure Fraction (f : ℂ → ℂ) where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  regular : ∀ x, Inside x → c*x+d ≠ 0
  eval : ∀ x, Inside x → f x = (a*x+b)/(c*x+d)

variable {f g : ℂ → ℂ}

theorem maps (p q : Triple) {z : ℂ} (hz : Inside z) : Inside (normalize p q z) := by
  change ‖z‖ ≤ 1 at hz
  exact hz.lt_or_eq.elim (fun h => (normalize_interior p q h).le)
    (fun h => (normalize_boundary p q h).le)

def chart (p q : Triple) : Fraction (normalize p q) := by
  let k : ℂ := scale p q
  let t : ℂ := shift p q
  let a := pole p
  let b := pole q
  refine ⟨b * (k * I - t + I), b * (k * I + t - I) * a,
    k * I - t - I, (k * I + t + I) * a, ?_, ?_⟩
  · intro z hz
    have hg (u : Triple) : 0 < MobiusChart.gap u := sub_pos.mpr u.property.2.2.2.2.2
    have hk : 0 < scale p q := div_pos (hg q) (hg p)
    convert den_ne_on_closed_disk (a := pole p) (t := shift p q) p.property.1 hk hz using 1
    dsimp [den,mid,k,t,a]
    ring
  · intro z _
    unfold MobiusChart.normalize diskMap
    congr 1 <;> dsimp [num,den,mid,k,t,a,b] <;> ring

def Fraction.comp (G : Fraction g) (F : Fraction f) (h : ∀ x, Inside x → Inside (f x)) :
    Fraction (g ∘ f) := by
  have eq (a b x : ℂ) (hx : Inside x) :
      (a*F.a + b*F.c)*x + (a*F.b+b*F.d) = (a*f x+b)*(F.c*x+F.d) := by
    rw [F.eval x hx]
    field_simp [F.regular x hx]
    ring
  refine ⟨G.a*F.a+G.b*F.c,G.a*F.b+G.b*F.d,G.c*F.a+G.d*F.c,G.c*F.b+G.d*F.d,?_,?_⟩
  · intro x hx
    rw [eq G.c G.d x hx]
    exact mul_ne_zero (G.regular _ (h x hx)) (F.regular x hx)
  · intro x hx
    rw [Function.comp_apply,G.eval _ (h x hx),eq G.a G.b x hx,eq G.c G.d x hx,
      mul_div_mul_right _ _ (F.regular x hx)]

theorem Fraction.difference (F : Fraction f) {x y : ℂ} (hx : Inside x) (hy : Inside y) :
    f x - f y = (F.a*F.d-F.b*F.c)*(x-y)/((F.c*x+F.d)*(F.c*y+F.d)) := by
  rw [F.eval x hx,F.eval y hy,div_sub_div _ _ (F.regular x hx) (F.regular y hy)]
  congr 1
  ring

theorem cayley_diff {a x y : ℂ} (hx : a ≠ x) (hy : a ≠ y) :
    cayley a x - cayley a y = 2*I*a*(x-y)/((a-x)*(a-y)) := by
  unfold cayley
  field_simp [sub_ne_zero.mpr hx,sub_ne_zero.mpr hy]
  ring

theorem Fraction.cayley_diff_map (F : Fraction f) {a x y : ℂ}
    (ha : Inside a) (hx : Inside x) (hy : Inside y)
    (hax : a ≠ x) (hay : a ≠ y) (hfx : f a ≠ f x) (hfy : f a ≠ f y) :
    cayley (f a) (f x) - cayley (f a) (f y) =
      2*I*(f a)*(F.c*a+F.d)^2/(F.a*F.d-F.b*F.c) * ((x-y)/((a-x)*(a-y))) := by
  have hd : F.a*F.d-F.b*F.c ≠ 0 := by
    intro h
    have hh := F.difference ha hx
    rw [h,zero_mul,zero_div] at hh
    exact hfx (sub_eq_zero.mp hh)
  rw [cayley_diff hfx hfy,F.difference hx hy,F.difference ha hx,F.difference ha hy]
  field_simp [F.regular a ha,F.regular x hx,F.regular y hy,hd,
    sub_ne_zero.mpr hax,sub_ne_zero.mpr hay]

theorem boundary_im {a z : ℂ} (ha : ‖a‖ = 1) (hz : ‖z‖ = 1) :
    (cayley a z).im = 0 := by simp [cayley_im,normSq_eq_norm_sq,ha,hz]

theorem interior_im {a z : ℂ} (ha : ‖a‖ = 1) (hz : ‖z‖ < 1) :
    0 < (cayley a z).im := by
  have hn : a ≠ z := fun h => ne_of_lt hz (h ▸ ha)
  rw [cayley_im,normSq_eq_norm_sq,normSq_eq_norm_sq,normSq_eq_norm_sq,ha]
  exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ hz (norm_nonneg _) (by norm_num)))
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) _)

theorem orientation_of {T : ℂ → ℂ} (F : Fraction T)
    (hb : ∀ z, ‖z‖ = 1 → ‖T z‖ = 1) (ht : ‖T 0‖ < 1)
    (hin : ∀ z w, Inside z → Inside w → T z = T w → z = w) (r : Triple) :
    (cayley (T (pole r)) (T (second r))).re <
    (cayley (T (pole r)) (T (third r))).re := by
  let a := pole r
  let x := third r
  let y := second r
  have ha : ‖a‖ = 1 := r.property.1
  have hx : ‖x‖ = 1 := r.property.2.2.1
  have hy : ‖y‖ = 1 := r.property.2.1
  have hax : a ≠ x := r.property.2.2.2.2.1
  have hay : a ≠ y := r.property.2.2.2.1
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hne (z : ℂ) (hz : Inside z) (h : a ≠ z) : T a ≠ T z := by
    intro he
    exact h (hin a z ha.le hz he)
  have haz : a ≠ 0 := by intro hh; simp [hh] at ha
  have cross :
      (cayley (T a) (T 0) - cayley (T a) (T y)) * (cayley a x - cayley a y) =
      (cayley (T a) (T x) - cayley (T a) (T y)) * (cayley a 0 - cayley a y) := by
    rw [F.cayley_diff_map ha.le h0.le hy.le haz hay (hne _ h0.le haz) (hne _ hy.le hay),
      F.cayley_diff_map ha.le hx.le hy.le hax hay (hne _ hx.le hax) (hne _ hy.le hay),
      cayley_diff hax hay,cayley_diff haz hay]
    ring
  have hta : ‖T a‖ = 1 := hb _ ha
  have htx : ‖T x‖ = 1 := hb _ hx
  have hty : ‖T y‖ = 1 := hb _ hy
  have hit : 0 < (cayley (T a) (T 0)).im := interior_im hta ht
  have hi := congrArg Complex.im cross
  simp only [mul_im,sub_im,sub_re,boundary_im ha hx,boundary_im ha hy,
    boundary_im hta htx,boundary_im hta hty,sub_zero,mul_zero,zero_mul,add_zero,zero_add] at hi
  have hxy : (cayley a y).re < (cayley a x).re := r.property.2.2.2.2.2
  exact sub_pos.mp (pos_of_mul_pos_left (lt_of_lt_of_eq (mul_pos hit (sub_pos.mpr hxy)) hi)
    (interior_im ha h0).le)

theorem orientation (p q r : Triple) :
    (cayley (normalize p q (pole r)) (normalize p q (second r))).re <
    (cayley (normalize p q (pole r)) (normalize p q (third r))).re :=
  orientation_of (chart p q) (fun _ h => normalize_boundary p q h)
    (normalize_interior p q (by simp)) (by
      intro x y hx hy he
      exact (normalize_inverse p q hx).symm.trans
        ((congrArg (normalize q p) he).trans (normalize_inverse p q hy))) r

end DiskDet.TripleAction
open Complex Set Filter Topology
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart
set_option maxHeartbeats 800000

theorem chart_inj (p q : Triple) {x y : ℂ} (hx : Inside x) (hy : Inside y)
    (h : normalize p q x = normalize p q y) : x = y :=
  (normalize_inverse p q hx).symm.trans
    ((congrArg (normalize q p) h).trans (normalize_inverse p q hy))

def act (p q r : Triple) : Triple :=
  ⟨(normalize p q (pole r),normalize p q (second r),normalize p q (third r)),
    normalize_boundary p q r.property.1,normalize_boundary p q r.property.2.1,
    normalize_boundary p q r.property.2.2.1,
    fun h => r.property.2.2.2.1 (chart_inj p q r.property.1.le r.property.2.1.le h),
    fun h => r.property.2.2.2.2.1 (chart_inj p q r.property.1.le r.property.2.2.1.le h),
    orientation p q r⟩

theorem ext {p q : Triple} (h : pole p = pole q) (k : second p = second q)
    (j : third p = third q) : p = q :=
  Subtype.ext (Prod.ext h (Prod.ext k j))

theorem act_source (p q : Triple) : act p q p = q :=
  ext (normalize_marks p q).1 (normalize_marks p q).2.1 (normalize_marks p q).2.2

theorem Fraction.unique {f : ℂ → ℂ} (F : Fraction f) (p q : Triple)
    (h : f (pole p) = pole q) (k : f (second p) = second q) (l : f (third p) = third q)
    {x : ℂ} (hx : Inside x) : f x = normalize p q x :=
  (F.eval x hx).trans (normalize_unique p q F.a F.b F.c F.d F.regular
    ((F.eval _ p.property.1.le).symm.trans h)
    ((F.eval _ p.property.2.1.le).symm.trans k)
    ((F.eval _ p.property.2.2.1.le).symm.trans l) hx)

theorem same (p : Triple) {x : ℂ} (hx : Inside x) : normalize p p x = x := by
  let F : Fraction id := ⟨1,0,0,1,by simp,by simp⟩
  exact (F.unique p p rfl rfl rfl hx).symm

theorem act_same (p r : Triple) : act p p r = r :=
  ext (same p r.property.1.le) (same p r.property.2.1.le) (same p r.property.2.2.1.le)

theorem move_chart (p q r : Triple) {x : ℂ} (hx : Inside x) :
    normalize p q x = normalize r (act p q r) x :=
  (chart p q).unique r _ rfl rfl rfl hx

theorem compose (p q r s : Triple) {x : ℂ} (hx : Inside x) :
    normalize p q (normalize r s x) = normalize r (act p q s) x := by
  obtain ⟨h,k,l⟩ := normalize_marks r s
  exact ((chart p q).comp (chart r s) (fun _ => maps r s)).unique r (act p q s)
    (congrArg (normalize p q) h) (congrArg (normalize p q) k) (congrArg (normalize p q) l) hx

theorem chain (p q r : Triple) {x : ℂ} (hx : Inside x) :
    normalize q r (normalize p q x) = normalize p r x := by
  rw [compose q r p q hx,act_source]

theorem act_comp (p q r s t : Triple) :
    act p q (act r s t) = act r (act p q s) t :=
  ext (compose p q r s t.property.1.le) (compose p q r s t.property.2.1.le)
    (compose p q r s t.property.2.2.1.le)

theorem act_inv (p q r : Triple) : act q p (act p q r) = r := by
  rw [act_comp,act_source,act_same]

theorem act_rebase (p q r s : Triple) : act p q s = act r (act p q r) s :=
  ext (move_chart p q r s.property.1.le) (move_chart p q r s.property.2.1.le)
    (move_chart p q r s.property.2.2.1.le)

theorem act_cancel (p q : Triple) : act p (act q p p) q = p := by
  rw [← act_rebase q p p q,act_source]

theorem continuous_eval {X : Type*} [TopologicalSpace X] {p q : X → Triple}
    {z : X → ℂ} (hp : Continuous p) (hq : Continuous q)
    (hz : Continuous z) (hi : ∀ x, Inside (z x)) :
    Continuous (fun x => normalize (p x) (q x) (z x)) := by
  have he : ∀ x, z x ∈ Metric.closedBall (0 : ℂ) 1 := fun x => by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (show ‖z x‖ ≤ 1 from hi x)
  exact continuous_normalize.comp ((hp.prodMk hq).prodMk (hz.subtype_mk he))

theorem continuous_act {X : Type*} [TopologicalSpace X] {p q r : X → Triple}
    (hp : Continuous p) (hq : Continuous q) (hr : Continuous r) :
    Continuous (fun x => act (p x) (q x) (r x)) := by
  have hu := continuous_subtype_val.comp hr
  exact ((continuous_eval hp hq hu.fst (fun x => (r x).property.1.le)).prodMk
    ((continuous_eval hp hq hu.snd.fst (fun x => (r x).property.2.1.le)).prodMk
      (continuous_eval hp hq hu.snd.snd (fun x => (r x).property.2.2.1.le)))).subtype_mk _

/-- Use t as the reference triple. A point p represents normalize t p,
and multiplication is composition in function order. -/
abbrev groupAt (t : Triple) : Group Triple :=
  letI : Mul Triple := ⟨act t⟩
  letI : One Triple := ⟨t⟩
  letI : Inv Triple := ⟨fun p => act p t t⟩
  Group.ofLeftAxioms (fun p q r => (act_comp t p t q r).symm) (act_same t) (act_cancel t)

theorem topological (t : Triple) :
    letI := groupAt t
    IsTopologicalGroup Triple := by
  letI := groupAt t
  exact { continuous_mul := continuous_act continuous_const continuous_fst continuous_snd
          continuous_inv := continuous_act continuous_id continuous_const continuous_const }

end DiskDet.TripleAction
open Complex Set Filter Topology
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart
set_option maxHeartbeats 800000

theorem cayley_at_one (z : ℂ) :
    (cayley 1 z).re = -2*z.im / normSq (1-z) := by
  simp only [cayley,I_mul_re,div_im,add_re,add_im,sub_re,sub_im,one_re,one_im]
  ring

def rootPoint (θ : ℝ) := Complex.exp ((θ:ℂ)*I)

theorem rootPoint_norm (θ : ℝ) : ‖rootPoint θ‖ = 1 := norm_exp_ofReal_mul_I θ

theorem rootPoint_ne {θ : ℝ} (h : Real.sin θ ≠ 0) : 1 ≠ rootPoint θ := by
  intro he
  have hi := congrArg Complex.im he
  rw [one_im,rootPoint,exp_ofReal_mul_I_im] at hi
  exact h hi.symm

theorem root_order {x y : ℝ} (hx : 0 < Real.sin x) (hy : Real.sin y < 0) :
    (cayley 1 (rootPoint x)).re < (cayley 1 (rootPoint y)).re := by
  have hd {θ : ℝ} (h : Real.sin θ ≠ 0) : 0 < normSq (1 - rootPoint θ) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr (rootPoint_ne h))
  rw [cayley_at_one,cayley_at_one]
  refine lt_trans (div_neg_of_neg_of_pos ?_ (hd hx.ne')) (div_pos ?_ (hd hy.ne))
  · rw [rootPoint,exp_ofReal_mul_I_im]
    exact mul_neg_of_neg_of_pos (by norm_num) hx
  · rw [rootPoint,exp_ofReal_mul_I_im]
    exact mul_pos_of_neg_of_neg (by norm_num) hy

/-- The exact three cube roots of unity in Definition 3.1. -/
def target : Triple := by
  have hx : 0 < Real.sin (2*Real.pi/3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hy : Real.sin (4*Real.pi/3) < 0 := by
    rw [show 4*Real.pi/3 = Real.pi/3 + Real.pi by ring,Real.sin_add_pi,neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  exact ⟨(1,rootPoint (2*Real.pi/3),rootPoint (4*Real.pi/3)),norm_one,
    rootPoint_norm _,rootPoint_norm _,rootPoint_ne hx.ne',rootPoint_ne hy.ne,root_order hx hy⟩

theorem to_target (p : Triple) :
    normalize p target (pole p) = 1 ∧
    normalize p target (second p) = rootPoint (2*Real.pi/3) ∧
    normalize p target (third p) = rootPoint (4*Real.pi/3) :=
  normalize_marks p target

/-- The deterministic logarithmic term has the cocycle in the order
required by the pullback action. -/
theorem log_cocycle (t p q : Triple) {z : ℂ} (hz : ‖z‖ < 1) :
    Real.log ‖deriv (normalize t (act t p q)) z‖ =
      Real.log ‖deriv (normalize t p) (normalize t q z)‖ +
      Real.log ‖deriv (normalize t q) z‖ := by
  have h : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hz
  have hn : normalize t q z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball] using normalize_interior t q hz
  have he : (normalize t p ∘ normalize t q) =ᶠ[𝓝 z] normalize t (act t p q) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h] with w hw
    exact compose t p t q (show ‖w‖ < 1 by simpa [Metric.mem_ball] using hw).le
  rw [← he.deriv_eq,deriv_comp z
    ((differentiableOn_normalize t p).differentiableAt (Metric.isOpen_ball.mem_nhds hn))
    ((differentiableOn_normalize t q).differentiableAt (Metric.isOpen_ball.mem_nhds h)),
    norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (deriv_normalize_ne_zero t p hn))
      (norm_ne_zero_iff.mpr (deriv_normalize_ne_zero t q h))]

open scoped ComplexConjugate
open Metric

theorem Fraction.realize {T : ℂ → ℂ} (F : Fraction T)
    (hb : ∀ z, ‖z‖ = 1 → ‖T z‖ = 1) (ht : ‖T 0‖ < 1)
    (hin : ∀ z w, Inside z → Inside w → T z = T w → z = w) (t : Triple) :
    ∃ p : Triple, ∀ z, Inside z → T z = normalize t p z := by
  let p : Triple := ⟨(T (pole t),T (second t),T (third t)),hb _ t.property.1,
    hb _ t.property.2.1,hb _ t.property.2.2.1,
    fun e => t.property.2.2.2.1 (hin _ _ t.property.1.le t.property.2.1.le e),
    fun e => t.property.2.2.2.2.1 (hin _ _ t.property.1.le t.property.2.2.1.le e),
    orientation_of F hb ht hin t⟩
  exact ⟨p,fun _ h => F.unique t p rfl rfl rfl h⟩

theorem translation (t : Triple) {u : ℂ} (hu : ‖u‖ < 1) :
    ∃ p : Triple, ∀ z, Inside z → UniformEmbedding.diskMap u z = normalize t p z := by
  have hd (z : ℂ) (hz : Inside z) : 1 + conj u * z ≠ 0 := by
    have hh : ‖conj u * z‖ < 1 := by
      rw [norm_mul,Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hu
    intro he
    rw [show conj u * z = -1 by linear_combination he,norm_neg,norm_one] at hh
    exact lt_irrefl _ hh
  let F : Fraction (UniformEmbedding.diskMap u) := ⟨1,u,conj u,1,
    fun z h => by rw [add_comm]; exact hd z h,
    fun z _ => by simp [UniformEmbedding.diskMap,add_comm]⟩
  apply F.realize (fun z h => UniformEmbedding.norm_diskMap hu ⟨z,h⟩)
    (by simpa [UniformEmbedding.diskMap] using hu) _ t
  intro z w hz hw he
  have hs : 1 - u * conj u ≠ 0 := by
    intro h
    have hn := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one,norm_mul,Complex.norm_conj] at hn
    nlinarith [norm_nonneg u]
  have he' := (div_eq_div_iff (hd z hz) (hd w hw)).mp he
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (1-u*conj u)*(z-w) = 0 by linear_combination he')).resolve_left hs

theorem rotation (t : Triple) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ p : Triple, ∀ z, Inside z → z*u = normalize t p z := by
  let F : Fraction (fun z => z*u) := ⟨u,0,0,1,by simp,by simp [mul_comm]⟩
  exact F.realize (fun z h => by simp [h,hu]) (by simp)
    (fun _ _ _ _ => mul_right_cancel₀ (norm_pos_iff.mp (by rw [hu]; norm_num))) t

theorem auto_map (t p : Triple) :
    MapsTo (normalize t p) (ball 0 1) (ball 0 1) :=
  fun _ hz => mem_ball_zero_iff.mpr (normalize_interior _ _ (mem_ball_zero_iff.mp hz))

theorem fixing_zero {F G : ℂ → ℂ} (hf : DifferentiableOn ℂ F (ball 0 1))
    (hg : DifferentiableOn ℂ G (ball 0 1))
    (hm : MapsTo F (ball 0 1) (ball 0 1)) (hn : MapsTo G (ball 0 1) (ball 0 1))
    (hi : LeftInvOn G F (ball 0 1)) (h0 : F 0 = 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ EqOn F (fun z => z*u) (ball 0 1) := by
  have hz : (0:ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have hg0 : G 0 = 0 := (congrArg G h0).symm.trans (hi hz)
  have he : (G ∘ F) =ᶠ[𝓝 (0:ℂ)] id :=
    by filter_upwards [isOpen_ball.mem_nhds hz] with z h using hi h
  have he' := he.deriv_eq
  rw [deriv_comp 0 (hg.differentiableAt (isOpen_ball.mem_nhds (hm hz)))
    (hf.differentiableAt (isOpen_ball.mem_nhds hz)),deriv_id,h0] at he'
  have hd := congrArg norm he'
  rw [norm_mul,norm_one] at hd
  have hu : ‖deriv F 0‖ = 1 := le_antisymm
    (norm_deriv_le_one_of_mapsTo_ball hf hm h0 one_pos)
    (hd ▸ mul_le_of_le_one_left (norm_nonneg _) (norm_deriv_le_one_of_mapsTo_ball hg hn hg0 one_pos))
  have hh := affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div hf
    (R₂ := 1) (by rwa [h0]) hz (by simp [hu])
  exact ⟨_,hu,by simpa [h0,smul_eq_mul] using hh⟩


theorem chart_continuous (t p : Triple) :
    ContinuousOn (normalize t p) (closedBall 0 1) := by
  apply continuousOn_iff_continuous_restrict.mpr
  exact continuous_normalize.comp ((continuous_const (y := (t,p))).prodMk continuous_id)

theorem chart_injective (t : Triple) {p q : Triple}
    (he : EqOn (normalize t p) (normalize t q) (ball 0 1)) : p = q := by
  have hc := he.of_subset_closure (chart_continuous t p) (chart_continuous t q)
    ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
  obtain ⟨a,b,c⟩ := normalize_marks t p
  obtain ⟨d,e,f⟩ := normalize_marks t q
  exact ext (a.symm.trans ((hc (mem_closedBall_zero_iff.mpr t.property.1.le)).trans d))
    (b.symm.trans ((hc (mem_closedBall_zero_iff.mpr t.property.2.1.le)).trans e))
    (c.symm.trans ((hc (mem_closedBall_zero_iff.mpr t.property.2.2.1.le)).trans f))

/-- Surjectivity onto the holomorphic automorphisms, with uniqueness
already on the open disk. No fractional formula or boundary values
of the input map are assumed. -/
theorem classify (t : Triple) {F G : ℂ → ℂ}
    (hf : DifferentiableOn ℂ F (ball 0 1)) (hg : DifferentiableOn ℂ G (ball 0 1))
    (hm : MapsTo F (ball 0 1) (ball 0 1)) (hn : MapsTo G (ball 0 1) (ball 0 1))
    (hi : LeftInvOn G F (ball 0 1)) :
    ∃! p : Triple, EqOn F (normalize t p) (ball 0 1) := by
  have hz : (0:ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  obtain ⟨p,hp⟩ := translation t (mem_ball_zero_iff.mp (hm hz))
  have hp0 : F 0 = normalize t p 0 := by
    simpa [UniformEmbedding.diskMap] using hp 0 (show ‖(0:ℂ)‖ ≤ 1 by simp)
  have hi' : LeftInvOn (G ∘ normalize t p) (normalize p t ∘ F) (ball 0 1) := by
    intro z h
    simp only [Function.comp_apply,normalize_inverse p t (mem_ball_zero_iff.mp (hm h)).le]
    exact hi h
  obtain ⟨u,hu,he⟩ := fixing_zero ((differentiableOn_normalize p t).comp hf hm)
    (hg.comp (differentiableOn_normalize t p) (auto_map t p))
    ((auto_map p t).comp hm) (hn.comp (auto_map t p)) hi'
    (by rw [Function.comp_apply,hp0]; exact normalize_inverse t p (by simp))
  obtain ⟨q,hq⟩ := rotation t hu
  have hh : EqOn F (normalize t (act t p q)) (ball 0 1) := by
    intro z h
    have hl := (mem_ball_zero_iff.mp h).le
    have he' : normalize p t (F z) = normalize t q z := (he h).trans (hq z hl)
    rw [← compose t p t q hl,← he',normalize_inverse p t (mem_ball_zero_iff.mp (hm h)).le]
  exact ⟨_,hh,fun _ h => chart_injective t (h.symm.trans hh)⟩


def closedAction (t p : Triple) : C(ClosedDisk, ℂ) :=
  ⟨fun z => normalize t p z,
    continuous_normalize.comp ((continuous_const (y := (t,p))).prodMk continuous_id)⟩

theorem closedAction_cont (t : Triple) : Continuous (closedAction t) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_normalize.comp
    (((continuous_const (y := t)).prodMk continuous_fst).prodMk continuous_snd)

def onCircle (z : ℂ) (h : ‖z‖ = 1) : ClosedDisk :=
  ⟨z,mem_closedBall_zero_iff.mpr h.le⟩

/-- Image coordinates give exactly the topology of uniform convergence
on the closed disk, including the boundary. -/
theorem closedAction_embedding (t : Triple) : Topology.IsEmbedding (closedAction t) := by
  let a := onCircle (pole t) t.property.1
  let b := onCircle (second t) t.property.2.1
  let c := onCircle (third t) t.property.2.2.1
  let e := fun f : C(ClosedDisk, ℂ) => (f a,f b,f c)
  have he : Continuous e :=
    (continuous_eval_const a).prodMk ((continuous_eval_const b).prodMk (continuous_eval_const c))
  apply Topology.IsEmbedding.of_comp (closedAction_cont t) he
  have hv : e ∘ closedAction t = Subtype.val := by
    funext p
    obtain ⟨h,k,l⟩ := normalize_marks t p
    exact Prod.ext h (Prod.ext k l)
  rw [hv]
  exact Topology.IsEmbedding.subtypeVal

end DiskDet.TripleAction

end
end
end
end
