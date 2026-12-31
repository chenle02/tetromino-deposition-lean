/-
Le Chen. Rightward propagation in the fast word of L:large-words. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.LargeWordsTarget
public import TetrominoDeposition.Cell.StepOpportunity
public import TetrominoDeposition.Ring.Dynamics

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Large

open Graphical TetrominoDeposition.Ring

/-- The rightward move uses the first two columns or the exposed left face. -/
private lemma forward {L : ℕ} {g : Mark} (hg : Cell.interacting g)
    (hw : Landing.width g < L) (x : ℤ) :
    ∃ b : ℤ, x ≤ b ∧ b ≤ x+1 ∧
      ∀ f : Surface L, f x ≤ launch f ((b : ZMod L), g) ((x+1 : ℤ) : ZMod L) := by
  obtain ⟨b,hb,hb',ho⟩ : ∃ b : ℤ, x ≤ b ∧ b ≤ x+1 ∧ Cell.offers g (x+1-b) (x-b) := by
    rcases (Cell.catalogue_moves g hg).2 with h | h
    · refine ⟨x, le_rfl, by omega, ?_⟩
      rwa [show x+1-x = 1 by omega, sub_self]
    · refine ⟨x+1, by omega, le_rfl, ?_⟩
      rwa [sub_self, show x-(x+1) = -1 by omega]
  refine ⟨b,hb,hb',fun f => ?_⟩
  have he : Edge ((b : ZMod L), g) (x+1) x (weight g (x+1-b) (x-b)) := by
    refine Or.inl ⟨x+1-b,ho.1,?_,x-b,ho.2.1,by omega,rfl⟩
    change (b : ZMod L) + ((x+1-b : ℤ) : ZMod L) = _
    rw [← Int.cast_add, show b + (x+1-b) = x+1 by omega]
  have hn : (0 : ℝ) ≤ (weight g (x+1-b) (x-b) : ℝ) := by exact_mod_cast ho.2.2
  exact (le_add_of_nonneg_right hn).trans (he.le hw f)

lemma right {L : ℕ} [NeZero L] {g : Mark} (hg : Cell.interacting g)
    (hw : Landing.width g < L) (a : ℤ) (n : ℕ) :
    ∃ v : List (Letter L), v.length = n ∧
      (∀ p ∈ v, p.2 = g ∧ p.1 ∈ band L a (a+n)) ∧
      ∀ (f : Surface L) (x : ZMod L), x ∈ band L a (a+n) → f a ≤ run v f x := by
  induction n with
  | zero =>
    refine ⟨[],rfl,by simp,?_⟩
    intro f x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Icc] at hj
    obtain rfl : j = a := by omega
    exact le_rfl
  | succ n ih =>
    obtain ⟨v,hv,hm,hr⟩ := ih
    obtain ⟨b,hb,hb',hf⟩ := forward hg hw (a+n)
    refine ⟨v ++ [((b : ZMod L), g)], by simp [hv], ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · obtain ⟨hp',hx⟩ := hm p h
        obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_Icc] at hj
        exact ⟨hp', Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr (by omega),he⟩⟩
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨rfl, Finset.mem_image.mpr ⟨b,Finset.mem_Icc.mpr (by omega),rfl⟩⟩
    · intro f x hx
      rw [run_snoc]
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Icc] at hj
      by_cases h : j ≤ a+n
      · exact (hr f _ (Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨hj.1,h⟩,rfl⟩)).trans
          (launch_grows (a := ((b : ZMod L),g)) hw _ _)
      · rw [show j = a+n+1 by omega]
        exact (hr f _ (Finset.mem_image.mpr ⟨a+n,Finset.mem_Icc.mpr (by omega),rfl⟩)).trans
          (hf (run v f))

end TetrominoDeposition.FiniteRing.Large
