/- Le Chen. V.3. Join panel optimizers without changing the boundary sites. Book, Chapters 16
and 20. Adapted from Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.AnchorClose.Best
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.SquareClose
open Shells Shells.Interior
open Cell (AxisZ Tag)
open Shells.Diameter (panel slab)
open Shells.Variables (Scales)

open Diameter (splicePanel)

variable {a t v : ℝ} {m : ℕ} {X : AxisZ} {q : ℕ → History}

private lemma cost_join (p q : History) (h : p.last = q.first) (v : ℝ) :
    Refill.cost v (p.join q) = Refill.cost v p + Refill.cost v q := by
  have he : Anchor.pay (p.join q) = Anchor.pay p + Anchor.pay q :=
    Crossing.Slab.III2.Panel.join_pay p q
  rw [Refill.cost,Refill.cost,Refill.cost,he]
  simp only [History.duration,History.join,h]
  ring

lemma join (hc : Cutting X) (hm : 0 < m)
    (hq : ∀ j < m, panel (a+j*t) t X (q j))
    (hh : ∀ j, j+1 < m → (q j).finish = (q (j+1)).start) (v : ℝ) :
    ∃ r, panel a (m*t) X r ∧ r.start = (q 0).start ∧ r.finish = (q (m-1)).finish ∧
      Refill.cost v r = ∑ j ∈ Finset.range m, Refill.cost v (q j) := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨q 0,?_,rfl,rfl,by simp⟩
      simpa using hq 0 hm
    obtain ⟨r,hr,hs,hf,hv⟩ := ih (Nat.pos_of_ne_zero hn)
      (fun j hj => hq j (Nat.lt_succ_of_lt hj)) (fun j hj => hh j (Nat.lt_succ_of_lt hj))
    have h₁ := hq n (Nat.lt_succ_self n)
    have h₂ : r.finish = (q n).start := by
      rw [hf,hh (n-1) (by omega),Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
    obtain ⟨hw,hw'⟩ := Diameter.splice_two hc hr h₁ h₂
    have he : a + (↑(n+1:ℕ):ℝ)*t = a+n*t+t := by rw [Nat.cast_succ]; ring
    refine ⟨r.join (q n),?_,hs,hw',?_⟩
    · rw [panel,he]
      exact hw
    · rw [cost_join _ _ (hr.2.2.trans h₁.2.1.symm),Finset.sum_range_succ,hv]

def CostFloor (X : AxisZ) (a T v W L : ℝ) : Prop :=
  ∀ p, panel a T X p → p.start ∈ siteWindow 0 W → -L ≤ Refill.cost v p

lemma losses {W L U : ℝ} {p : History} (hc : Cutting X) (hs : FiniteSearch X)
    (ht : 0 < t) (hm : 0 < m) (hf : CostFloor X a (m*t) v W L)
    (hp : panel a (m*t) X p) (hw : p.start ∈ siteWindow 0 W) (hu : Refill.cost v p ≤ U) :
    ∃ q : ℕ → History,
      (∀ j < m, Best (a+j*t) t X (splicePanel p a t j) (q j)) ∧
      (∑ j ∈ Finset.range m, (Refill.cost v (splicePanel p a t j) - Refill.cost v (q j))) ≤ U+L := by
  have : Nonempty History := ⟨p⟩
  obtain ⟨h₁,h₂,h₃⟩ := panel_total hc ht hp v
  choose! q hq using fun j hj => best_exists hs (h₁ j hj)
  have hj (j : ℕ) (hj : j+1 < m) : (q j).finish = (q (j+1)).start :=
    (hq j (by omega)).2.1.2.trans ((h₂ j hj).trans (hq _ hj).2.1.1.symm)
  obtain ⟨r,hr,hstart,_,hcost⟩ := join hc hm (fun j h => (hq j h).1) hj v
  have hzero := hstart.trans ((hq 0 hm).2.1.1.trans (twin_panel_zero hc hp))
  have hlow := hf _ hr (hzero.symm ▸ hw)
  refine ⟨q,hq,?_⟩
  rw [Finset.sum_sub_distrib,h₃,← hcost]
  linarith only [hlow,hu]

end TetrominoDeposition.Sh.SquareClose
