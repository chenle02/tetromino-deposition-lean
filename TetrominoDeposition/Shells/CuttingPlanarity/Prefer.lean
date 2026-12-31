/-
Le Chen. Choose a winner by the first strict improvement on a layer. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Ordinary
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.CuttingPlanarity

/-- The second history improves the first while preserving all earlier sites. -/
def Prefer (right : Bool) (a b : Layer) (p q : History) : Prop :=
  ∃ c : Layer, IsLayer none c ∧ c ∈ Icc a b ∧
    (if right then p.site c < q.site c else q.site c < p.site c) ∧
    ∀ d, IsLayer none d → d ∈ Icc a b → d < c → p.site d = q.site d

lemma prefer_irrefl {right : Bool} {a b : Layer} {p : History} :
    ¬ Prefer right a b p p := by
  rintro ⟨c,_,_,h,_⟩
  split at h <;> exact lt_irrefl _ h

lemma prefer_trans {right : Bool} {a b : Layer} {p q r : History}
    (hp : Prefer right a b p q) (hq : Prefer right a b q r) :
    Prefer right a b p r := by
  obtain ⟨c,hc,ic,hpc,ep⟩ := hp
  obtain ⟨d,hd,id',hqd,eq⟩ := hq
  rcases lt_trichotomy c d with h | h | h
  · refine ⟨c,hc,ic,?_,fun e he ie l => (ep e he ie l).trans (eq e he ie (l.trans h))⟩
    rw [← eq c hc ic h]
    exact hpc
  · subst d
    refine ⟨c,hc,ic,?_,fun e he ie l => (ep e he ie l).trans (eq e he ie l)⟩
    by_cases hr : right = true
    · rw [ite_eq_left hr] at hpc hqd ⊢
      exact lt_trans hpc hqd
    · rw [ite_eq_right hr] at hpc hqd ⊢
      exact lt_trans hqd hpc
  · refine ⟨d,hd,id',?_,fun e he ie l => (ep e he ie (l.trans h)).trans (eq e he ie l)⟩
    rw [ep d hd id' h]
    exact hqd

lemma exists_preferred (right : Bool) (a b : Layer) {W : Set History}
    (hf : W.Finite) (hne : W.Nonempty) :
    ∃ p ∈ W, ∀ q ∈ W, ¬ Prefer right a b p q := by
  refine Set.Finite.induction_on (motive := fun S _ =>
    S.Nonempty → ∃ p ∈ S, ∀ q ∈ S, ¬ Prefer right a b p q) W hf ?_ ?_ hne
  · rintro ⟨p,hp⟩
    exact (Set.notMem_empty p hp).elim
  · intro x S _ _ ih _
    by_cases hs : S.Nonempty
    · obtain ⟨p,hp,hm⟩ := ih hs
      by_cases hx : Prefer right a b p x
      · refine ⟨x,Set.mem_insert x S,?_⟩
        intro q hq h
        rcases Set.mem_insert_iff.mp hq with rfl | hq
        · exact prefer_irrefl h
        · exact hm q hq (prefer_trans hx h)
      · refine ⟨p,Set.mem_insert_of_mem x hp,?_⟩
        intro q hq
        rcases Set.mem_insert_iff.mp hq with rfl | hq
        · exact hx
        · exact hm q hq
    · refine ⟨x,Set.mem_insert x S,?_⟩
      intro q hq
      rcases Set.mem_insert_iff.mp hq with rfl | hq
      · exact prefer_irrefl
      · exact (hs ⟨q,hq⟩).elim

end TetrominoDeposition.Shells.CuttingPlanarity
