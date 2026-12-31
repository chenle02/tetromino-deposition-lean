/-
Le Chen. The search from an input site, read backwards, is a search from an output site
nearby. So one kind of depth test controls both ends of a path. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SlabMesh

@[expose] public section

open Set

namespace TetrominoDeposition.Cell

open Graphical

namespace Slab

variable {n : Counts}

lemma series_offsets {s : Time} {J J' C C' : Finset ℤ} (hJ : J ⊆ J') (hC : C ⊆ C') {k : ℕ}
    {x : ℤ} {w : Set Time} (h : series n s J C k x w) : series n s J' C' k x w := by
  induction k generalizing x w with
  | zero => trivial
  | succ k ih =>
    obtain ⟨u,hu,j,hj,hr,c,hc,ht⟩ := h
    exact ⟨u,hu,j,hJ hj,hr,c,hC hc,ih ht⟩

/-- A forward search of k launches from x, after a backward one of m launches
that ends at x, is a backward search of m + k launches from a site within k. -/
lemma ahead_back {s₀ s t : Time} {k m : ℕ} {x : ℤ}
    (h : ahead n t {0} {-1,0,1} k x s) (h₀ : s₀ ≤ s) (hst : s ≤ t)
    (hm : series n s₀ {0} {-1,0,1} m x (Ioc s₀ s)) :
    ∃ y : ℤ, |y - x| ≤ (k:ℤ) ∧ series n s₀ {0} {-1,0,1} (m+k) y (Ioc s₀ t) := by
  induction k generalizing x s m with
  | zero => exact ⟨x,by simp,series_mono hm (Ioc_subset_Ioc_right hst)⟩
  | succ k ih =>
    obtain ⟨u,hu,c,hc,hr,j,hj,ht⟩ := h
    have hu₀ : s₀ < u := h₀.trans_lt hu.1
    have hm' : series n s₀ {0} {-1,0,1} (m+1) (x-c+j) (Ioc s₀ u) := by
      refine ⟨u,⟨hu₀,le_rfl⟩,j,hj,by simpa using hr,c,hc,?_⟩
      have e : x - c + j - j + c = x := by ring
      rw [e]
      exact series_mono hm fun v hv => ⟨hv.1,hv.2.trans_lt hu.1⟩
    obtain ⟨y,hy,hs⟩ := ih ht hu₀.le hu.2 hm'
    refine ⟨y,?_,by rwa [show m + (k+1) = m + 1 + k by ring]⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hj
    rw [abs_le] at hy ⊢
    push_cast
    omega

/-- If no output search within k of z has k launches, no search from z has. -/
theorem reach_of_chains {a c : Time} (hac : a ≤ c) {z : ℤ} {k : ℕ}
    (h : ∀ y : ℤ, |y - z| ≤ (k:ℤ) → ¬ chain n a k y (Ioc a c)) (side : EndFixed) :
    ¬ reach side n a c z k := by
  have up : ∀ y, series n a {0} {-1,0,1} k y (Ioc a c) → chain n a k y (Ioc a c) := fun y g =>
    (chain_series n a k y _).2 (series_offsets (by decide) (by decide) g)
  intro g
  cases side with
  | output => exact h z (by simp) (up z g)
  | input =>
    obtain ⟨y,hy,hs⟩ := ahead_back (m := 0) g le_rfl hac trivial
    rw [zero_add] at hs
    exact h y hy (up y hs)

end Slab

end TetrominoDeposition.Cell
