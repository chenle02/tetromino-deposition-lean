/- Le Chen. I6. Adapted from Sh/Lower/WaitLine. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightLower.WaitBox
public import TetrominoDeposition.Sh.UprightContacts.Core.Order
public import TetrominoDeposition.Sh.UprightLower.Offers
public import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical Contacts
open Cell.Competition (Value letters)

private lemma wait_max {l r : ℝ} (hd : |l-r| = 3/4) (x y : ℝ) :
    max (l+x) (r+y) ≤ l+x+(1+|y-x|) ∧ max (l+x) (r+y) ≤ r+y+(1+|y-x|) := by
  have hl := le_abs_self (l-r)
  have hr := neg_le_abs (l-r)
  have hx := le_abs_self (y-x)
  have hy := neg_le_abs (y-x)
  constructor <;> apply max_le <;> linarith

/-- The tolerance accounts separately for the arrival gap of 3/4
and the difference in continuations. -/
private lemma wait_bound {P : ℤ → Value × Value} {i : ℤ} {H : Profile ℝ}
    (h : WaitBox.Edge P i H) (j : ℤ) :
    let V := fun z => max (P z).1 (P z).2 + (H z : Value)
    let d := 1 + |H (i+1) - H i|
    V j ≤ V i + (d : Value) ∧ V j ≤ V (i+1) + (d : Value) := by
  obtain ⟨l,r,hl,hr,hd,hb⟩ := h
  obtain ⟨hx,hy⟩ := wait_max hd (H i) (H (i+1))
  dsimp only
  constructor
  · refine (hb j).trans ?_
    rw [hl,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe]
    exact hx
  · refine (hb j).trans ?_
    rw [hr,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe]
    exact hy

variable {m : Counts} {s t Δ : Time} {a : ℤ}

/-- Fix the change of colour from one large box. For each competing
site take a box large enough for its continuation and both neighbours.
Arrival order fixes the same boundary in all these boxes. -/
lemma wait_line (hd : MoveDuality) (hn : good m) (hst : s ≤ t) {n : ℕ} (hy : 1 ≤ n)
    (h : ∃ᶠ q : ℕ in atTop, waitTie (Finset.Icc (-q : ℤ) q) n a Δ t (Cell.fieldOf m full) s) :
    lineTie m t s n a Δ := by
  have ord := IntegerContacts.arrivalMonge pathMaxima hn hst (offer_sep hy a)
  have hq : Tendsto (fun q : ℕ => Finset.Icc (-q : ℤ) q) atTop atTop := Finset.tendsto_Icc_neg
  have he := hq.eventually (WaitBox.eventually_edge hd hn hst n a Δ)
  obtain ⟨_,hw,hb⟩ := (h.and_eventually he).exists
  obtain ⟨i,hi,hl,_⟩ := hb hw
  refine ⟨i,hi,hl,i,hi,?_⟩
  intro j
  obtain ⟨_,hw',hb',f₀,f₁,f₂⟩ := (h.and_eventually
    (he.and ((hq.eventually (fold_eventually hd hn s i)).and
      ((hq.eventually (fold_eventually hd hn s (i+1))).and
       (hq.eventually (fold_eventually hd hn s j)))))).exists
  obtain ⟨k,hk,_,K,hK,hh⟩ := hb' hw'
  have e := ord.opposite_unique ((offer_opp _ _ _ n a k).mpr hk) ((offer_opp _ _ _ n a i).mpr hi)
  subst k
  have g₀ : read (letters full K) i = continuation m s i := f₀ K hK
  have g₁ : read (letters full K) (i+1) = continuation m s (i+1) := f₁ K hK
  have g₂ : read (letters full K) j = continuation m s j := f₂ K hK
  have g := wait_bound hh j
  dsimp only at g
  rw [g₀,g₁,g₂] at g
  exact g

end TetrominoDeposition.Sh.Upright.Ties
