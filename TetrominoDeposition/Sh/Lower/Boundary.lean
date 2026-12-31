/-
Le Chen. Arrival scores on either side of the first switch. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Lower.Origins
public import TetrominoDeposition.Sh.Lower.TurnEvent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.Lower

open Graphical Cell.Competition

/-- In either case i is the departing site and j the waiting site.
The two candidate prefixes differ by the one unit earned at i. -/
def Boundary (Y : Pair) (k i j : ℤ) (s : ℝ) : Prop :=
  (i = k ∧ j = k+1 ∧ Y.left k = ((s-1:ℝ):Value) ∧ Y.right (k+1) = (s:Value)) ∨
  (i = k+1 ∧ j = k ∧ Y.left k = (s:Value) ∧ Y.right (k+1) = ((s-1:ℝ):Value))

variable {i j k : ℤ} {e : Bool} {h : Profile ℝ} {Y : Pair} {x : ℝ}

private lemma depart {v : Value} {r : ℝ} (hv : v + 1 + (r:Value) = x) :
    v = ((x-r-1:ℝ):Value) := by
  have hm : v + ((1+r:ℝ):Value) = x := by
    rw [WithBot.coe_add,WithBot.coe_one,← add_assoc]
    exact hv
  rw [old_score hm, sub_add_eq_sub_sub_swap]

lemma boundary (ho : Ordered Y k)
    (hl : evaluates Y.left (MoveSearch.readRow 1 (i,e) h) x)
    (hr : evaluates Y.right (MoveSearch.readRow 1 (i,e) h) x)
    (hb : ¬ shared Y (MoveSearch.readRow 1 (i,e) h) x x)
    (ha : sharedAt (MoveSearch.act 1 Y i e) h x x j) :
    e = true ∧ Boundary Y k i j (x - h j) := by
  rcases origin hl ha.1 with old|⟨he,hn,hL,hI⟩
  · rcases origin hr ha.2 with same|⟨he,hn,hR,hI⟩
    · exact (hb ⟨j,old,same⟩).elim
    have hj := left_unique ho old hr
    have hi := right_unique ho hR hl hb
    have ei : i = k+1 := by omega
    have ej : j = k := by omega
    have er : MoveSearch.readRow 1 (i,e) h j = h j := ite_eq_right (by change j ≠ i; omega)
    rw [er] at old
    subst i j
    exact ⟨he,Or.inr ⟨rfl,rfl,old_score old,depart hI⟩⟩
  · rcases origin hr ha.2 with same|⟨_,_,hR,_⟩
    · have hj := right_unique ho same hl hb
      have hi := left_unique ho hL hr
      have ei : i = k := by omega
      have ej : j = k+1 := by omega
      have er : MoveSearch.readRow 1 (i,e) h j = h j := ite_eq_right (by change j ≠ i; omega)
      rw [er] at same
      subst i j
      exact ⟨he,Or.inl ⟨rfl,rfl,depart hI,old_score same⟩⟩
    · exact (hb ⟨i,hL,hR⟩).elim

variable {U V : List Letter} {y a : ℤ}

def Wins (Y : Pair) (h : Profile ℝ) (x : ℝ) : Prop :=
  evaluates Y.left h x ∧ evaluates Y.right h x

lemma win_prefix (hd : MoveDuality) (ht : flatTie y a (U ++ V)) :
    Wins (contest y a U).original (read V) (read (U ++ V) 0) := by
  have e : read (U ++ V) 0 = read (U ++ V) y + a := ht
  simp only [read,List.foldr_append] at e ⊢
  have g := contest_values hd y a U (read V)
  refine ⟨g.1,?_⟩
  rw [e,add_comm]
  exact g.2

lemma switch_info (hd : MoveDuality) (hg : MoveGain) (hy : 1 ≤ y)
    (ht : turned y a U (i,e) V) (ha : flatTie y a (U ++ (i,e)::V)) :
    let p := contest y a U
    let x := read (U ++ (i,e)::V) 0
    e = true ∧ ∃ j, Boundary p.original p.cut i j (x - read V j) ∧
      sharedAt (MoveSearch.act 1 p.original i e) (read V) x x j := by
  intro p x
  have g := win_prefix hd ha
  have hn : ¬ shared p.original (read ((i,e)::V)) x x :=
    ht.1 U [] (List.append_nil U).symm
  have hs := ht.2
  unfold meetWord at hs
  simp only [contest_last, List.append_assoc,List.singleton_append] at hs
  obtain ⟨j,hj⟩ := hs
  obtain ⟨he,hb⟩ := boundary (i := i) (e := e) (h := read V)
    (contest_order hg hy a U) g.1 g.2 hn hj
  exact ⟨he,j,hb,hj⟩

end TetrominoDeposition.Sh.Lower
