/-
Le Chen. T:sh-order, II. Independent short tilted gains below a long optimum. Uses Q0's
anchor field and Cell.RandomIndex.picked_law. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Words
public import TetrominoDeposition.Sh.AnchorShape
public import TetrominoDeposition.Cell.GreedyLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical Cell

open scoped Classical
open Anchor

namespace Batch

abbrev Payoff := (ℤ → ℝ) × (EndFixed → ℝ → ℝ)

def wins (h : ℝ) (X : Payoff) (i : ℤ) : Prop :=
  0 ≤ X.1 i ∧ X.2 .output h = X.1 i + h*i

lemma selector (h : ℝ) : ∃ f : Payoff → ℤ, Measurable f ∧
    ∀ X, (∃ i, wins h X i) → wins h X (f X) := by
  let e := Equiv.intEquivNat.symm
  let A := fun X k => wins h X (e k) ∨ ¬ ∃ i, wins h X i
  have ex (X) : ∃ k, A X k := by
    by_cases hw : ∃ i, wins h X i
    · obtain ⟨i,hi⟩ := hw
      exact ⟨e.symm i,Or.inl (by simpa using hi)⟩
    exact ⟨0,Or.inr hw⟩
  have ms (i : ℤ) : MeasurableSet {X | wins h X i} :=
    by
      have h1 : Measurable (fun X : Payoff => X.1 i) := measurable_fst.eval
      have h2 : Measurable (fun X : Payoff => X.2 .output h) := measurable_snd.eval.eval
      exact (measurableSet_le (measurable_const (a := (0:ℝ))) h1).inter
        (measurableSet_eq_fun h2 (h1.add_const (h*i)))
  have ma (k) : MeasurableSet {X | A X k} :=
    (ms (e k)).union (show MeasurableSet {X | ∃ i, wins h X i} by
      rw [ofPred_exists]; exact MeasurableSet.iUnion ms).compl
  exact ⟨fun X => e (Nat.find (ex X)),(measurable_of_countable e).comp (measurable_find ex ma),
    fun X hx => (show A X _ from Nat.find_spec (ex X)).resolve_right (not_not.mpr hx)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

abbrev Past (a : Time) := ℤ → {w : Window // w.val.2 ≤ a} → Payoff

def extend (a : Time) (X : Past a) : AnchorField :=
  fun z w => if h : w.val.2 ≤ a then X z ⟨w,h⟩ else 0

lemma extend_meas (a : Time) : Measurable (extend a) := by
  refine Measurable.of_eval fun z => Measurable.of_eval fun w => ?_
  by_cases h : w.val.2 ≤ a
  · simp only [extend,dite_eq_left h]
    exact measurable_id.eval.eval
  · simp only [extend,dite_eq_right h]
    exact measurable_const

lemma origin_law (hm : Clocks P N) (h : ℝ) (T : Time) (z : ℤ) :
    IdentDistrib (anchorScore N T h z) (anchorScore N T h 0) P P := by
  have hs := score_move (ρ := 1) ⟨zero_lt_one,le_rfl⟩ hm z 0 T .output h
  rw [start_window] at hs
  exact hs

/-- The continuation is selected by a countable index measurable in the
last window. Its law in the earlier windows is the same at every site. -/
lemma gains (hm : Clocks P N) (h : ℝ) (T : Time) (m : ℕ) (z : ℤ) :
    ∃ F : AnchorField → Gains m, Measurable F ∧
      (∀ X Y : AnchorField, (∀ i w, w.val.2 ≤ (m : Time)*T → X i w = Y i w) → F X = F Y) ∧
      HasLaw (fun ω => F (anchorField 1 (N ω))) (draws m (P.map (anchorScore N T h 0))) P ∧
      ∀ n, good n → exactDepth n → (∑ i, F (anchorField 1 n) i) ≤
        score 1 n Sh.full z (initialWindow (m*T)) .output h := by
  have ht : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  let ν := P.map (anchorScore N T h 0)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (origin_law hm h T 0).aemeasurable_fst).mpr inferInstance
  induction m generalizing z with
  | zero =>
    refine ⟨fun _ => Fin.elim0, measurable_const,fun _ _ _ => rfl,⟨aemeasurable_const,?_⟩,?_⟩
    · rw [Measure.map_const,measure_univ,one_smul,draws,Measure.pi_of_empty _ Fin.elim0]
    · intro n hn hd
      rw [Fintype.sum_empty]
      exact ((scoreMaxima 1 (unit_mem ht) n hn Sh.full z _ h).2 hd .output).2.1
  | succ m ih =>
    let a := (m:Time)*T
    let w := near .output T a
    obtain ⟨pick,hp,hok⟩ := selector h
    choose G mg ge law dom using ih
    let f := fun X : AnchorField => ((X z w).2 .output h,pick (X z w))
    have mf : Measurable f :=
      measurable_id.eval.eval.snd.eval.eval.prodMk (hp.comp measurable_id.eval.eval)
    let F := fun X : AnchorField => prepend m ((f X).1,G (z + (f X).2) X)
    have mF : Measurable F := by
      have mG : Measurable (fun p : AnchorField × ℤ => G (z+p.2) p.1) :=
        measurable_from_prod_countable_left (fun i => mg (z+i))
      exact (prepend_meas m).comp (mf.fst.prodMk (mG.comp (measurable_id.prodMk mf.snd)))
    have eq : ((m+1 : ℕ) : Time)*T = a + T := by simp [a,add_mul]
    refine ⟨F,mF,?_,?_,?_⟩
    · intro X Y he
      rw [eq] at he
      have ef : f X = f Y := by simp only [f,he z w (show w.val.2 ≤ a + T from le_rfl)]
      simp only [F,ef]
      rw [ge _ X Y (fun i u hu => he i u (hu.trans le_self_add))]
    · let X := fun ω => anchorField 1 (N ω)
      let Y := fun ω (i : ℤ) (v : {v : Window // v.val.2 ≤ a}) => X ω i v.val
      let L := fun Z : AnchorField => ((Z z (initialWindow T)).2 .output h,
        pick (Z z (initialWindow T)))
      have ml : Measurable L :=
        measurable_id.eval.eval.snd.eval.eval.prodMk (hp.comp measurable_id.eval.eval)
      obtain ⟨hi,hd⟩ := (anchorRestart 1 ht Ω P N hm).1 a
      have ind : IndepFun (f ∘ X) Y P := hi.symm.comp (ml.comp measurable_snd) measurable_snd
      have md : IdentDistrib (f ∘ X) (L ∘ X) P P := hd.comp (ml.comp measurable_snd)
      have my : AEMeasurable Y P := by
        have mx : AEMeasurable X P := measurable_snd.comp_aemeasurable hd.aemeasurable_snd
        have ms : Measurable (fun Z : AnchorField => fun i (v : {v : Window // v.val.2 ≤ a}) =>
            Z i v.val) := Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
          measurable_id.eval.eval
        exact ms.comp_aemeasurable mx
      let g := fun i : ℤ => G (z+i) ∘ extend a
      have eg (i) (ω) : g i (Y ω) = G (z+i) (X ω) := by
        apply ge
        intro j u hu
        exact dite_eq_left hu
      have hy (i) : P.map (g i ∘ Y) = draws m ν := by
        rw [show g i ∘ Y = G (z+i) ∘ X from funext (eg i)]
        exact (law (z+i)).map_eq
      have hx : P.map (Prod.fst ∘ f ∘ X) = ν :=
        (md.comp measurable_fst).map_eq.trans (origin_law hm h T z).map_eq
      have H := picked_law (g := g) (fun i => (mg _).comp (extend_meas a))
        md.aemeasurable_fst my ind hx hy
      simp only [Function.comp_apply,eg] at H
      exact H
    · intro n hn hd
      let Z := anchorField 1 n z w
      let i := pick Z
      have hw : wins h Z i := hok Z (score_attained (side := .output) (u := h)
        (w := w) (z := z) (unit_mem ht) hn hd).1
      have H := join_score (side := .output) (z := z) (u := h) (i := i)
        (unit_mem ht) hn hd T a hw.1
      rw [show far .output T a = initialWindow a from start_window a,add_comm T a] at H
      rw [eq,Fin.sum_univ_succ]
      simp only [F,prepend,Fin.cons_zero,Fin.cons_succ]
      change Z.2 .output h + ∑ j, G (z+i) (anchorField 1 n) j ≤ _
      rw [hw.2]
      exact (add_le_add le_rfl (dom (z+i) n hn hd)).trans H

end Batch

end TetrominoDeposition.Sh.PhysicalScale
