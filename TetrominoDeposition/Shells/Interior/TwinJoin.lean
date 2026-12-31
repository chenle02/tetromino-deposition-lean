/-
Le Chen. Join panel optimizers for the simultaneous bound on losses. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.TwinLead
public import TetrominoDeposition.Shells.Diameter.SpliceJoin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab spliceFace splicePanel)
open Variables (Scales)

variable {a t v : ℝ} {m : ℕ} {X : AxisZ} {q : ℕ → History}

private lemma cost_join (p q : History) (h : p.last = q.first) (v : ℝ) :
    (p.join q).cost v = p.cost v + q.cost v := by
  rw [History.cost,History.cost,History.cost,Diameter.splice_join_reward,Int.cast_add]
  simp only [History.duration,History.join,h]
  ring

lemma twin_join (hc : Cutting X) (hm : 0 < m)
    (hq : ∀ j < m, panel (a+j*t) t X (q j))
    (hh : ∀ j, j+1 < m → (q j).finish = (q (j+1)).start) (v : ℝ) :
    ∃ r, panel a (m*t) X r ∧ r.start = (q 0).start ∧ r.finish = (q (m-1)).finish ∧
      r.cost v = ∑ j ∈ Finset.range m, (q j).cost v := by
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

def PanelFloor (X : AxisZ) (a T v W L : ℝ) : Prop :=
  ∀ p, panel a T X p → p.start ∈ siteWindow 0 W → -L ≤ p.cost v

lemma twin_losses {W L U : ℝ} {p : History} (hc : Cutting X) (hs : FiniteSearch X)
    (ht : 0 < t) (hm : 0 < m) (hf : PanelFloor X a (m*t) v W L)
    (hp : panel a (m*t) X p) (hw : p.start ∈ siteWindow 0 W) (hu : p.cost v ≤ U) :
    ∃ q : ℕ → History,
      (∀ j < m, TwinBest (a+j*t) t X (splicePanel p a t j) (q j)) ∧
      (∑ j ∈ Finset.range m, ((splicePanel p a t j).cost v - (q j).cost v)) ≤ U+L := by
  have : Nonempty History := ⟨p⟩
  obtain ⟨h₁,h₂,h₃⟩ := twin_panel_sum hc ht hp v
  choose! q hq using fun j hj => twin_best hs (h₁ j hj)
  have hj (j : ℕ) (hj : j+1 < m) : (q j).finish = (q (j+1)).start :=
    (hq j (by omega)).2.1.2.trans ((h₂ j hj).trans (hq _ hj).2.1.1.symm)
  obtain ⟨r,hr,hstart,_,hcost⟩ := twin_join hc hm (fun j h => (hq j h).1) hj v
  have hzero := hstart.trans ((hq 0 hm).2.1.1.trans (twin_panel_zero hc hp))
  have hlow := hf _ hr (hzero.symm ▸ hw)
  refine ⟨q,hq,?_⟩
  rw [Finset.sum_sub_distrib,h₃,← hcost]
  linarith only [hlow,hu]

end TetrominoDeposition.Shells.Interior
