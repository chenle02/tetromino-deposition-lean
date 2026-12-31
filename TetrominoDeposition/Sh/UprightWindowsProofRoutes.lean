/-
Le Chen. T:sh-order, I12e. Comparing the physical integer passage values with book
rewards. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofMatch
public import TetrominoDeposition.Bar.MeetingIdentityClosure
public import TetrominoDeposition.Cell.WordValue

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Graphical Cell
open Bar (barMarks edgeMarks pval)
open Bar.Parent (same_output same_readers weight_shift covers lift_route)
open Anchor (pre)

universe u

variable {n : Counts} {b : Bits} {s t : Time} {w : Set Time} {x y q : ℤ} {l : List ℤ}

/-- Reverse the route conversion of Bar.Parent.lift_route. The offset word and its endpoints are
unchanged. -/
lemma lower_route (hr : Route n (barMarks b) s y w l x q) :
    ∃ z : ℤ, Route n (marks b) s y w l x z ∧ q = 3 * (l.length:ℤ) + z := by
  induction hr with
  | stop no =>
    exact ⟨0,.stop fun _ hu h => no _ hu (covers.mpr h),by simp⟩
  | @step y w u i g c cs x z hu hf hj hl hc _ ih =>
    let e := b (i,Function.leftLim (n i) u)
    have hg : ((1,e):Mark) = g := hf.2
    subst g
    rw [same_output] at hj
    rw [same_readers] at hc
    have he : y-i = 0 := by simpa only [(cell_data e).1,Finset.mem_singleton] using hj
    obtain ⟨r,hr,hz⟩ := ih
    have fire : fires n (marks b) i u (cell e) := ⟨hf.1,rfl⟩
    refine ⟨_,.step hu fire hj (fun _ hv h => hl _ hv (covers.mpr h)) hc hr,?_⟩
    rw [he,weight_shift _ _ hc,List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

lemma value (hr : Route n (marks b) s y w l x q) :
    ((3 * (l.length:ℤ) + q : ℤ):ℝ) / 4 = reward (3/4) l := by
  have he : q = (l.count 0:ℤ) := congrArg (fun p => p.2.2) (route_value hr)
  rw [he,reward]
  push_cast
  ring

variable {p : History}

theorem pay_le (paths : UprightPaths.{u}) (hn : good n) (hst : s ≤ t)
    (hp : path n (pre t) (pre s) p) (hy : p.start = y) (hx : p.finish = x) :
    (pay p : WithBot ℝ) ≤ quarter (pval n edgeMarks s t x y) := by
  have hm := ((paths.agreement n hn).2 s t hst y).1 x p.word (pay p)
  obtain ⟨⟨k,hk⟩,he⟩ := hm.mpr ⟨p,hp,hy,hx,rfl,rfl⟩
  have h := best_weight hn hst ⟨p.word,lift_route hk⟩
  obtain ⟨z,hz,_⟩ := optimal_weight hn hst (fun hb => WithBot.coe_ne_bot
    (le_bot_iff.mp (h.trans_eq hb)))
  rw [hz,WithBot.coe_le_coe] at h
  change Cell.passage n edgeMarks s t x y = (z:WithBot ℤ) at hz
  rw [he,← value hk,Bar.Winner.pval_coe hz,quarter,WithBot.map_coe,WithBot.coe_le_coe]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem attained (paths : UprightPaths.{u}) (hn : good n) (hst : s ≤ t)
    {r : ℝ} (he : quarter (pval n edgeMarks s t x y) = (r:WithBot ℝ)) :
    ∃ p, path n (pre t) (pre s) p ∧ p.start = y ∧ p.finish = x ∧ pay p = r := by
  have hb : Cell.passage n edgeMarks s t x y ≠ ⊥ := by
    intro h
    rw [quarter,pval,h] at he
    exact WithBot.coe_ne_bot he.symm
  obtain ⟨q,hq,l,hr⟩ := optimal_weight hn hst hb
  obtain ⟨k,hk,hkq⟩ := lower_route (b := full) hr
  rw [Bar.Winner.pval_coe hq,quarter,WithBot.map_coe,WithBot.coe_eq_coe,hkq,value hk] at he
  obtain ⟨p,hp,hy,hx,_,hv⟩ :=
    (((paths.agreement n hn).2 s t hst y).1 x l r).mp ⟨⟨k,hk⟩,he.symm⟩
  exact ⟨p,hp,hy,hx,hv⟩

end TetrominoDeposition.Sh.Upright.Windows
