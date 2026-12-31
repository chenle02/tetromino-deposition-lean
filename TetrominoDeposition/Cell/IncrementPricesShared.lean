/-
Le Chen. The wait count, part 1: a shared ancestor at a cut is one site through which both
searches attain their maxima. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.IncrementPricesTarget
public import TetrominoDeposition.Cell.AncestorWinner

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Graphical

namespace IncrementPrices

variable {n : Counts} {B R : Bits} {r t : Time} {u : ℝ} {y j : ℤ}

/-- Some best path to output y at time t passes through site j at time r:
the passage from (r, j) is finite and completes the best score at r. -/
def Through (n : Counts) (B : Bits) (u : ℝ) (r t : Time) (y j : ℤ) : Prop :=
  let H := flow realStep n (marks B) 0 (initialLine u)
  ∃ q : ℤ, passage n (marks B) r t j y = (q : WithBot ℤ) ∧ H r j + q = H t y

/-- The selected ancestor at any cut lies on a best path, for every
priority. -/
lemma ancestor_through (hn : good n) (B R : Bits) (u : ℝ) (hr : r ≤ t) (y : ℤ) :
    Through n B u r t y (ancestor u r t ((n,B),R) y) := by
  let h := initialLine u
  let C := bestParents n B 0 t h true R
  let H := flow realStep n (marks B) 0 h r
  obtain ⟨hp,hm⟩ := (parentSelection.2 n hn B 0 t h true R).2 r t
    bot_le hr le_rfl (Ioc r t) Ioo_subset_Ioc_self Subset.rfl y
  have hg := profile_max (b:=marks B) (s:=r) (t:=t) (y:=y) hn H
  have hc : flow realStep n (marks B) r H t y = flow realStep n (marks B) 0 h t y :=
    congrFun (flow_comp reads_real hn (marks B) h (bot_le : (0:Time) ≤ r) hr).symm y
  have hv : offer H (selected n C (Ioc r t) y) = flow realStep n (marks B) r H t y := by
    obtain ⟨q,hq,eq⟩ := hg.1
    exact le_antisymm (hg.2 (mem_image_of_mem _ hp)) (eq ▸ (hm q hq).1)
  have hw : (selected n C (Ioc r t) y).2.2 ∈
      weightsAt n (marks B) r t (selected n C (Ioc r t) y).2.1 y := ⟨_,hp⟩
  have hb := best_weight hn hr hw
  obtain ⟨q,eq,cs,hcs⟩ := optimal_weight hn hr
    (ne_bot_of_le_ne_bot (WithBot.coe_ne_bot) hb)
  have hq : offer H (cs,(selected n C (Ioc r t) y).2.1,q) ≤
      offer H (selected n C (Ioc r t) y) := (hm _ hcs).1
  have hle : (selected n C (Ioc r t) y).2.2 ≤ q := by
    rw [eq] at hb; exact WithBot.coe_le_coe.mp hb
  have hge : q ≤ (selected n C (Ioc r t) y).2.2 := by
    have : (q:ℝ) ≤ ((selected n C (Ioc r t) y).2.2 : ℝ) := by
      simpa only [offer, add_le_add_iff_left] using hq
    exact_mod_cast this
  refine ⟨(selected n C (Ioc r t) y).2.2,?_,hv.trans hc⟩
  have e : q = (selected n C (Ioc r t) y).2.2 := le_antisymm hge hle
  rw [← e]
  exact eq

/-- An early meeting under a common priority gives one site at the cut that
is optimal for both outputs. -/
lemma shared_through (hn : good n) (hr : r ≤ t)
    (he : ancestor u r t ((n,B),R) 0 = ancestor u r t ((n,B),R) y) :
    ∃ j, Through n B u r t 0 j ∧ Through n B u r t y j :=
  ⟨_,ancestor_through hn B R u hr 0,he ▸ ancestor_through hn B R u hr y⟩

/-- Such a site turns a tie of the two totals into equal passage scores. -/
lemma Through.price {a : ℤ} (h : Through n B u r t 0 j) (g : Through n B u r t y j)
    (ha : flow realStep n (marks B) 0 (initialLine u) t 0 -
      flow realStep n (marks B) 0 (initialLine u) t y = a) :
    ∃ q : ℤ, passage n (marks B) r t j 0 = (q : WithBot ℤ) ∧
      passage n (marks B) r t j y = ((q - a : ℤ) : WithBot ℤ) := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := g
  refine ⟨p,hp,?_⟩
  have : (q:ℝ) = ((p - a : ℤ) : ℝ) := by push_cast; linarith
  rw [hq, Int.cast_injective this]

end IncrementPrices

end TetrominoDeposition.Cell
