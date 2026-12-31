/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.ComparisonTree

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D p : ParentHistory} {n : Counts} {C : Parents}
  {u : ℝ} {r v t T : Time} {w : Set Time} {y i j : ℤ} {z : Slot} {l m : List Slot}

variable {A : ParentHistory} {s a b : Time} {e d : Bool} {c : ℤ}

variable {Λ : Finset ℤ} {x : TrialField} {δ : unitInterval} {J F G : List Slot}
  {K M : Bits}

/-- At a retained extra point the test really was positive. This
uses the actual output bits, even on runs which later stop. -/
lemma extra_suffix (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (hout : ∀ i, i ∉ J → M i = K i) (hJ : J = F ++ G)
    (s : State) (hs : s.past = (F.map M).reverse)
    (hr : (run δ true (G.map (slotRule u r T p J K)) s (G.map x)).past.reverse =
      J.map M) :
    ∀ z ∈ G, keepMask x z = false → M z = true → slotEligible u r T p M z = true := by
  induction G generalizing F s with
  | nil => simp
  | cons j G ih =>
    let E := slotRule u r T p J K
    let b := (x j).1 || (true && active (E j) s && (x j).2)
    let s' := advance δ (E j) s b
    change (run δ true (G.map E) s' (G.map x)).past.reverse = _ at hr
    have hb : b = M j := by
      obtain ⟨ys,hy,_⟩ := respects_path (δ:ℝ) s' (L:=G.map E) (l:=G.map x) (by simp)
      have he := hy.symm.trans hr
      simp [s',advance,hs,hJ] at he
      exact he.1
    have he : J = (F ++ [j]) ++ G := by simp [hJ]
    have hs' : s'.past = ((F ++ [j]).map M).reverse := by simp [s',advance,hb,hs]
    intro z hz hk hm
    rcases List.mem_cons.mp hz with rfl | hz
    · change (x z).1 = false at hk
      have ht : E z s.past = true := by
        have := hb.trans hm
        simp [b,hk,active] at this
        exact this.1.1
      rw [hs] at ht
      exact (h.rule hp hJ hout u).symm.trans ht
    exact ih he s' hs' hr z hz hk hm

lemma extra_eligible (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (hk : keepMask x z = false) (hm : changedMask δ u r T p J x z = true) :
    z ∈ J ∧ slotEligible u r T p (changedMask δ u r T p J x) z = true := by
  have hz : z ∈ J := by
    by_contra hn
    rw [outside_changed δ u r T p x hn,hk] at hm
    contradiction
  refine ⟨hz,?_⟩
  exact extra_suffix (F:=[]) (G:=J) (δ:=δ) (x:=x) (u:=u)
    (M:=changedMask δ u r T p J x) (K:=exteriorMask J (keepMask x)) h hp
    (fun _ hn => exterior_changes δ u r T p x hn) rfl initial rfl
    (read_changes h.distinct δ u r T p x).symm z hz hk hm

end TetrominoDeposition.Cell
