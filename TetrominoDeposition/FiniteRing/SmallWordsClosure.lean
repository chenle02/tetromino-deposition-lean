/-
Le Chen. L:small-words. The same multiset yields a uniform gap of one. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.SmallWords.Choice
public import TetrominoDeposition.FiniteRing.SmallWords.Climb
public import TetrominoDeposition.FiniteRing.SmallWords.Order
public import TetrominoDeposition.FiniteRing.SmallWords.Slow
public import TetrominoDeposition.FiniteRing.SmallWords.Sweeps

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace TetrominoDeposition.FiniteRing

open Graphical TetrominoDeposition.Ring

theorem smallWords : SmallWords := by
  intro L _ μ _ ha hl hp he
  obtain ⟨g,i,b,hg,hi,wg,wi,ht,hb⟩ := Small.choice ha hp he
  let n := L-1
  let k := 2 * (8*n+1)
  obtain ⟨l,ml,hleft⟩ := Small.collect ht wi
  obtain ⟨c,z,mc,hclimb⟩ := Small.climb wg k
  obtain ⟨r,mr,hright⟩ := Small.distribute ht wi z
  obtain ⟨w,mw,hslow⟩ := Small.slow wg wi hb n
  let v := l ++ c ++ r
  have hm : (v.map Prod.snd).Perm (w.map Prod.snd) := by
    rw [show v = l ++ c ++ r from rfl, List.map_append, List.map_append,
      ml, mc, mr, mw, two_mul n, List.replicate_add n n, List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _
  have hw : Fits w := by
    intro a h
    have hk : a.2 ∈ w.map Prod.snd := List.mem_map_of_mem h
    rw [mw] at hk
    rcases List.mem_append.mp hk with h | h
    · rwa [List.eq_of_mem_replicate h]
    · rwa [List.eq_of_mem_replicate h]
  have len : w.length = 2 * (8*n+1) + 2*n := by
    simpa only [List.length_map, List.length_append, List.length_replicate]
      using congrArg List.length mw
  have hlen : v.length = w.length := by simpa only [List.length_map] using hm.length_eq
  refine ⟨v,w, Small.order hl hw (by omega) hm ?_, fun _ _ hz => (hz (Finset.mem_univ _)).elim,
    by dsimp only [n] at len; omega, Small.costs hg hi hm mw⟩
  intro f x
  dsimp only [v]
  rw [run_append, run_append]
  exact (hslow f x).trans ((add_le_add (hleft f) le_rfl).trans
    ((hclimb (run l f)).trans (hright _ x)))

end TetrominoDeposition.FiniteRing
