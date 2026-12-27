import DiskDet.BulkLimit
import DiskDet.DiskPerimeter
import DiskDet.TranslationTail
import DiskDet.ChangingBoundary

/-! # Joint coordinates for the changing-boundary disk

Replacing the harmonic law requires a comparison uniform in all the
retained coordinates. We split the infinite Gaussian sequence exactly
and lift the translations to the product with the independent bulk. -/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 850000
namespace DiskDet.Sobolev
noncomputable section
namespace Change
open SequenceLaw Readout ModeChange ModeChange.TranslationTail Gaussian
abbrev Seq := ℕ → ℝ
abbrev Sample := Seq × State

def sampleLaw (q : ℝ) (P : Measure State) := (source q).prod P

variable {P : Measure State} [IsProbabilityMeasure P]

instance (q : ℝ) : IsProbabilityMeasure (sampleLaw q P) := by unfold sampleLaw; infer_instance

def head (n m : ℕ) (z : Sample) : Block n (2*m) :=
  (firstModes n z.1,firstModes (2*m) z.2.1)

theorem measurable_head (n m : ℕ) : Measurable (head n m) :=
  ((measurable_firstModes n).comp measurable_fst).prodMk
    ((measurable_firstModes _).comp (measurable_fst.comp measurable_snd))

theorem head_join {n : ℕ} (x : Vec n) (y : Seq) :
    firstModes n (joinBlocks (x,y)) = x := by
  funext i
  change Sum.elim x y ((finSumNatEquiv n).symm (i : ℕ)) = _
  rw [← finSumNatEquiv_apply_left i,Equiv.symm_apply_apply]
  rfl

theorem splice_join {n : ℕ} (x : Vec n) (y : Seq) :
    splice 1 0 n (joinBlocks (x,y)) = joinBlocks ((0 : Vec n),y) := by
  funext i
  obtain ⟨a,rfl⟩ := (finSumNatEquiv n).surjective i
  cases a with
  | inl j =>
    rw [splice,if_pos (by simp),zero_mul]
    simp only [joinBlocks,Equiv.symm_apply_apply]
    rfl
  | inr j =>
    rw [splice,if_neg (by simp),one_mul]
    simp only [joinBlocks,Equiv.symm_apply_apply]
    rfl

def assemble (n : ℕ) (z : Seq × Vec n × State) : Sample := (joinBlocks (z.2.1,z.1),z.2.2)

local instance (n : ℕ) (q : ℝ) : IsProbabilityMeasure (modes (N := n) q 0) := by
  unfold modes
  infer_instance

theorem assemble_law (q : ℝ) (n : ℕ) :
    MeasurePreserving (assemble n) ((source q).prod ((modes (N := n) q 0).prod P))
      (sampleLaw q P) := by
  have hj : MeasurePreserving (joinBlocks (N := n))
      ((modes q 0).prod (source q)) (source q) :=
    ⟨measurable_join,join_law n (fun _ => gaussianReal 0 (variance q))⟩
  have he : MeasurePreserving Prod.swap ((source q).prod (modes (N := n) q 0))
      ((modes q 0).prod (source q)) := Measure.measurePreserving_swap
  exact (((hj.comp he).prod (MeasurePreserving.id P))).comp
    (measurePreserving_prodAssoc (source q) (modes q 0) P).symm

def erase (n : ℕ) (z : Sample) := splice 1 0 n z.1

theorem measurable_erase (n : ℕ) : Measurable (erase n) := by
  apply measurable_pi_lambda
  intro i
  unfold erase splice
  split <;> fun_prop

theorem tail_independent (q : ℝ) (n m : ℕ) :
    IndepFun (erase n) (head n m) (sampleLaw q P) := by
  have hp := assemble_law (P := P) q n
  let f := fun y : Seq => joinBlocks ((0 : Vec n),y)
  let g := fun w : Vec n × State => (w.1,firstModes (2*m) w.2.1)
  have hf : Measurable f := measurable_join.comp (measurable_const.prodMk measurable_id)
  have hg : Measurable g := measurable_fst.prodMk
    ((measurable_firstModes _).comp (measurable_fst.comp measurable_snd))
  have he : erase n ∘ assemble n = f ∘ Prod.fst := by
    funext z
    exact splice_join _ _
  have hh : head n m ∘ assemble n = g ∘ Prod.snd := by
    funext z
    simp only [Function.comp_apply,head,assemble,head_join,g]
  have hi : IndepFun (erase n ∘ assemble n) (head n m ∘ assemble n)
      ((source q).prod ((modes q 0).prod P)) := by
    rw [he,hh]
    exact indepFun_prod hf hg
  have h₁ := measurable_erase n
  have h₂ := measurable_head n m
  rw [indepFun_iff_map_prod_eq_prod_map_map h₁.aemeasurable h₂.aemeasurable,
    ← hp.map_eq,Measure.map_map (h₁.prodMk h₂) hp.measurable,Measure.map_map h₁ hp.measurable,
    Measure.map_map h₂ hp.measurable]
  exact (indepFun_iff_map_prod_eq_prod_map_map (h₁.comp hp.measurable).aemeasurable
    (h₂.comp hp.measurable).aemeasurable).mp hi

variable {k : ℕ} {q b : ℝ}

def liftTranslation (q : ℝ) (d : Translation P k) : Translation (sampleLaw q P) k where
  w := d.w ∘ Prod.snd
  p := d.p
  R z := d.R (z.1.2,z.2)
  T u := Prod.map id (d.T u)
  mw := d.mw.comp measurable_snd
  mp := d.mp
  mR := d.mR.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  mT u := measurable_id.prodMap (d.mT u)
  pos := d.pos
  fin := d.fin
  mass := d.mass
  shift u z := d.shift u z.2
  translate u := by
    have hm : Measurable (fun ω => d.p (d.w ω - u) / d.p (d.w ω) * d.R (ω,-u)) :=
      ((d.mp.comp (d.mw.sub measurable_const)).div (d.mp.comp d.mw)).mul
        (d.mR.comp (measurable_id.prodMk measurable_const))
    rw [sampleLaw,← Measure.map_prod_map _ _ measurable_id (d.mT u),Measure.map_id,
      d.translate,prod_withDensity_right hm]
    rfl

theorem lift_control {d : Translation P k} {cost : Vec k → ℝ}
    (h : d.Controlled cost) : (liftTranslation q d).Controlled cost := fun z => h z.2

theorem lift_correction (q : ℝ) (d : Translation P k) :
    (liftTranslation q d).correction = d.correction := by
  funext v
  have hm : Measurable (fun ω => d.R (ω,v-d.w ω)) :=
    d.mR.comp (measurable_id.prodMk (measurable_const.sub d.mw))
  have he := lintegral_map hm measurable_snd (μ := (source q).prod P)
  rw [Measure.map_snd_prod,measure_univ,one_smul] at he
  exact congrArg ENNReal.toReal he.symm

def liftShift {m : ℕ} {ξ : State → ℝ}
    (d : Shift P (TranslationTail.projection coeff m) ξ b) (q : ℝ) (n : ℕ) :
    Shift (sampleLaw q P) (head n m) (ξ ∘ Prod.snd) b where
  T := Prod.map id d.T
  D := d.D ∘ Prod.snd
  mT := measurable_id.prodMap d.mT
  mD := d.mD.comp measurable_snd
  translate := by
    rw [sampleLaw,← Measure.map_prod_map _ _ measurable_id d.mT,Measure.map_id,
      d.translate,prod_withDensity_right d.mD]
    rfl
  lower z := d.lower z.2
  preserve := by
    intro z
    refine Prod.ext rfl ?_
    funext i
    have he := congrArg (fun p => TranslationTail.pairing p (HarmonicMass.mode i.val)) (d.preserve z.2)
    simpa only [TranslationTail.projection,coeff,coordinate i.isLt] using he

def loss (B : SmoothBasis) (n : ℕ) (z : Sample) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * dist (partialSum (bulk B.e) n z.1) (field id (bulk B.e) z.1) ^ 2)

theorem loss_independent (B : SmoothBasis) {q : ℝ} (hq : 0 < q) (n m : ℕ) :
    IndepFun (loss B n) (head n m) (sampleLaw q P) := by
  let f := fun y : Seq => ENNReal.ofReal (2 * ‖field id (bulk B.e) y‖ ^ 2)
  have hm : Measurable f := by
    have := measurable_field id (bulk B.e)
    unfold f
    fun_prop
  apply ((tail_independent (P := P) q n m).comp hm measurable_id).congr _ Filter.EventuallyEq.rfl
  unfold sampleLaw
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (bulk_ae B hq)] with z hz
  change f (splice 1 0 n z.1) = _
  unfold f loss
  rw [field_splice id strictMono_id _ z.1 hz,one_smul,zero_sub,neg_smul,one_smul,
    ← sub_eq_add_neg,dist_comm,dist_eq_norm]

theorem loss_limit (B : SmoothBasis) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n => ∫⁻ z, loss B n z ∂sampleLaw q P) atTop (𝓝 0) := by
  apply (bulk_loss_limit B hq).congr'
  refine Eventually.of_forall fun n => ?_
  let f := fun x => ENNReal.ofReal
    (2 * dist (partialSum (bulk B.e) n x) (field id (bulk B.e) x) ^ 2)
  have hm : Measurable f := by
    have := measurable_field id (bulk B.e)
    unfold f partialSum
    fun_prop
  have h := lintegral_map hm measurable_fst (μ := sampleLaw q P)
  rw [sampleLaw,Measure.map_fst_prod,measure_univ,one_smul] at h
  exact h

end Change

end
end DiskDet.Sobolev
