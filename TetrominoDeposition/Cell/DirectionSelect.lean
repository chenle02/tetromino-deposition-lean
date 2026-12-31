module

public import TetrominoDeposition.Cell.DirectionWinners
public import TetrominoDeposition.Cell.PastRead
public import TetrominoDeposition.Cell.SplitCopies

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

def near (W : Set (ℤ × ℤ)) (a : ℝ) (p : ℤ × ℤ) : Prop :=
  p ∈ W ∧ ∀ q ∈ W, (q.2:ℝ) ≤ p.2 + a

def orient (τ : Bool) (i : ℤ) : ℤ := if τ then i else -i

def outer (W : Set (ℤ × ℤ)) (a : ℝ) (τ : Bool) (p : ℤ × ℤ) : Prop :=
  near W a p ∧ ∀ q, near W a q → orient τ q.1 ≤ orient τ p.1

/-- Take the extreme input among all near winners. On a null set a fixed
fallback is permitted. The cut is taken even on that set. -/
def select (t : Time) (a : ℝ) (τ : Bool) (r : Catalogue) : ℤ × ℤ :=
  Graphical.pick (outer (tested (atCut t r) 0 (initialWindow t) .output) a τ) id (0,0)

lemma meas_select (t : Time) (a : ℝ) (τ : Bool) : Measurable (select t a τ) := by
  let W := fun r => tested (atCut t r) 0 (initialWindow t) .output
  have h (p : ℤ × ℤ) : MeasurableSet {r | p ∈ W r} :=
    (atCut_meas t) (tested_meas _ _ _ p)
  have g (p : ℤ × ℤ) : MeasurableSet {r | near (W r) a p} :=
    (h p).inter (test_forall fun q => test_imp (h q) (test_const ((q.2:ℝ) ≤ p.2+a)))
  refine measurable_pick (p := fun r => outer (W r) a τ) (f := fun _ => id)
    (a := fun _ => (0,0)) ?_ (fun _ => measurable_const) measurable_const
  exact fun p => (g p).inter (test_forall fun q => test_imp (g q)
    (test_const (orient τ q.1 ≤ orient τ p.1)))

lemma read_choices {n : Counts} (hn : good n) (m : Marks) (t : Time) :
    tested (atCut t (n,m)) 0 (initialWindow t) .output =
      choices n m 0 (initialWindow t) .output := by
  rw [← tested_eq hn]
  ext p
  simp only [tested,atCut,mem_ofPred_eq,past_probe hn.1 m
    (show (initialWindow t).val.2 ≤ t from le_rfl)]

lemma outer_pick {n : Counts} (hn : good n) (hd : exactDepth n) (m : Marks) (t : Time)
    {a : ℝ} (ha : 0 ≤ a) (τ : Bool) :
    outer (choices n m 0 (initialWindow t) .output) a τ (select t a τ (n,m)) := by
  let W := choices n m 0 (initialWindow t) .output
  have hf : W.Finite := finite_choices hn hd
  obtain ⟨q,hq,_⟩ := zero_choice hn m 0 (initialWindow t) .output
  obtain ⟨p,hp,hbest⟩ := hf.exists_maximalFor Prod.snd W (show W.Nonempty from ⟨_,hq⟩)
  have hp' : near W a p := by
    refine ⟨hp,fun b hb => le_trans ?_ (le_add_of_nonneg_right ha)⟩
    exact_mod_cast le_of_not_gt fun h => h.not_ge (hbest hb h.le)
  have hn' : {b | near W a b}.Finite := hf.subset fun _ hb => hb.1
  obtain ⟨z,hz,hh⟩ := hn'.exists_maximalFor (fun b => orient τ b.1) {b | near W a b} ⟨p,hp'⟩
  have ho : outer W a τ z := ⟨hz,fun b hb => le_of_not_gt fun h => h.not_ge (hh hb h.le)⟩
  have hu : uniqueAt (outer W a τ) z := by
    refine ⟨ho,?_⟩
    intro b hb
    have eq := (ho.2 b hb.1).antisymm (hb.2 z hz)
    have hx : b.1 = z.1 := by cases τ <;> simpa [orient] using eq
    have e₁ := hb.1.1
    have e₂ := ho.1.1
    simp only [W,choices,mem_ofPred_eq,hx] at e₁ e₂
    exact Prod.ext hx (WithBot.coe_eq_coe.mp (e₁.symm.trans e₂))
  rw [select,read_choices hn, Graphical.pick_eq _ _ hu]
  exact ho

end TetrominoDeposition.Cell.Direction
