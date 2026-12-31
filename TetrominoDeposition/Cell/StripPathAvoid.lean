/-
Le Chen. Visits of the chosen maximizing word on a regular grid. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripPathRecurse
public import TetrominoDeposition.Cell.StripPathSection

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripPath

variable {n : Counts} {b : Bits} {s t r T : Time} {w : Set Time}
  {x y z a d q : ℤ} {l cs : List ℤ}

variable {F : ℤ → Set Time} {top : Bool}

lemma avoid_of_clear (h : Route n (marks b) 0 y w l x q)
    (hw : w = queryTimes top 0 t) (hc : clearCuts F n b y w l)
    (h₀ : ∀ y, 0 ∉ F y) (ht : t ∉ F y) : avoids F n b top t y l := by
  induction h generalizing top t with
  | stop hn =>
    rw [avoids]
    refine ⟨clear_vertical hw hc (h₀ _) ht (fun u hu h => (hn u hu h).elim), ?_⟩
    rw [hw] at hn
    exact fun _ hu hr => hn _ hu (cover_iff.mpr hr)
  | @step y w r a g c l x k hr hf hit hm hd _ ih =>
    have hay : y = a := sub_eq_zero.mp (Finset.mem_singleton.mp
      (fits_launch (cell_fit b) hf hit hd).1)
    subst a
    have htail := tail_clear hw hr hf hit hm hd hc
    have hh := clear_last hc hr hm (y+c) (step_size hf hd)
    have hv := clear_vertical hw hc (h₀ _) ht hm
    subst w
    rw [avoids]
    refine ⟨r,hr,hf.1,fun _ hs hg => hm _ hs (cover_iff.mpr hg),?_,hv,
      ih (top := false) (t := r) rfl htail hh⟩
    rw [← hf.2] at hd
    exact hd

lemma safe (h : Route n (marks b) 0 0 (Ioc 0 T) l x q)
    (h₀ : ∀ z, 0 ∉ F z)
    (hs : ∀ t ∈ Ioc 0 T, ∀ z d, upper n b T l t z d →
      ∀ a : ℤ, |a-z| ≤ 1 → t ∉ F a) :
    avoids F n b true T 0 l := by
  have hc : clearCuts F n b 0 (Ioc 0 T) l := by
    intro t ht p e he z k hp
    have heq : Ioc 0 T ∩ Ioi t = Ioc t T := by
      ext u
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ht.1.trans h.1,h.2⟩,h.1⟩⟩
    rw [heq] at hp
    exact hs t ht z k ⟨p,e,hp,he⟩
  refine avoid_of_clear h rfl hc h₀ ?_
  rcases eq_or_lt_of_le (show 0 ≤ T from bot_le) with he | he
  · exact he ▸ h₀ 0
  exact clear_last hc ⟨he,le_rfl⟩ (fun _ hv _ => hv.2) 0 (by simp)

end StripPath

end TetrominoDeposition.Cell
