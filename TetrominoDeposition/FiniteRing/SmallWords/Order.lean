/-
Le Chen. L:small-words, order on the full ring and positive letter masses. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.SmallWordsTarget
public import TetrominoDeposition.Ring.Dynamics

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace TetrominoDeposition.FiniteRing.Small

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {g i : Mark} {μ : Measure Mark}

lemma all_sites (L : ℕ) [NeZero L] : Finset.univ = band L 0 ((L : ℤ) - 1) := by
  refine Finset.eq_univ_of_forall (s := band L 0 ((L : ℤ) - 1)) ?_ |>.symm
  intro x
  refine Finset.mem_image.mpr ⟨x.val, Finset.mem_Icc.mpr ?_, ?_⟩
  · have := x.val_lt
    omega
  · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

lemma order {v w : List (Letter L)} (hl : L ≤ 9) (hw : Fits w)
    (hn : 1 ≤ w.length) (hp : (v.map Prod.snd).Perm (w.map Prod.snd))
    (hg : ∀ (f : Surface L) x, run w f x + 1 ≤ run v f x) :
    WordPair v w Finset.univ Finset.univ := by
  have he : v.length = w.length := by simpa only [List.length_map] using hp.length_eq
  refine ⟨he.symm ▸ hn, he, hp, Finset.mem_univ _, fun _ _ _ _ => Finset.mem_univ _,
    ⟨0, (L:ℤ)-1, ?_, ?_, all_sites L⟩, fun _ _ => Finset.mem_univ _, ?_⟩
  · have := NeZero.pos L
    omega
  · omega
  · intro f
    exact ⟨run_grows hw f, fun x => (le_add_of_nonneg_right zero_le_one).trans (hg f x),
      fun x _ => hg f x⟩

omit [NeZero L] in
lemma costs {v w : List (Letter L)} {m n : ℕ}
    (hg : 0 < μ.real {g}) (hi : 0 < μ.real {i})
    (hp : (v.map Prod.snd).Perm (w.map Prod.snd))
    (hm : w.map Prod.snd = List.replicate m g ++ List.replicate n i)
    (a : Letter L) (ha : a ∈ v ++ w) :
    0 < μ.real {a.2} ∧ LineVariance.leastMass μ ≤ μ.real {a.2} := by
  have hk : a.2 ∈ w.map Prod.snd := by
    rcases List.mem_append.mp ha with h | h
    · exact hp.subset (List.mem_map_of_mem h)
    · exact List.mem_map_of_mem h
  have hpos : 0 < μ.real {a.2} := by
    rw [hm] at hk
    rcases List.mem_append.mp hk with h | h
    · rwa [List.eq_of_mem_replicate h]
    · rwa [List.eq_of_mem_replicate h]
  exact ⟨hpos, csInf_le ⟨0, fun _ h => h.1.le⟩ ⟨hpos,a.2,rfl⟩⟩

end TetrominoDeposition.FiniteRing.Small
