/-
Le Chen. I10i V.2. Read an extreme by excluding better scores and ties which beat it at
some layer. Book, Chapter 20. Adapts Shells.Selected.InspectChosen to the bar.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.Inspect

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Cell (AxisZ)
open Shells
open Diameter (slab Visible)
open Selected (Fall fall_iff inspect_fall)

variable {m : ℕ} {site : Fin m → ℤ} {offer : Fin m → ℝ} {right : Bool}
  {T : ℝ} {X : AxisZ} {p : History}

private lemma win_iff {f : Price} :
    Near X 0 T f 0 p ↔ slab 0 T X p ∧ ∃ s, scored f p s ∧
      ∀ q u, slab 0 T X q → scored f q u → u ≤ s := by
  constructor
  · rintro ⟨hp,s,M,hs,hM,hsl⟩
    exact ⟨hp,s,hs,fun q u hq hu => (hM.2 ⟨q,hq,hu⟩).trans (sub_nonpos.mp hsl)⟩
  · rintro ⟨hp,s,hs,h⟩
    exact ⟨hp,s,s,hs,⟨⟨p,hp,hs⟩,fun _ ⟨q,hq,hu⟩ => h q _ hq hu⟩,sub_nonpos.mpr le_rfl⟩

private lemma chosen_iff (hX : RegularAxis X) :
    Chosen T site offer right X p ↔
      ∃ s, slab 0 T X p ∧ scored (Free site offer) p s ∧
        (¬ ∃ q u, slab 0 T X q ∧ scored (Free site offer) q u ∧ s < u) ∧
        ¬ ∃ q u, slab 0 T X q ∧ scored (Free site offer) q u ∧ u = s ∧ Fall right T X p q := by
  constructor
  · intro h
    obtain ⟨hp,s,hs,hmax⟩ := win_iff.mp h.1
    refine ⟨s,hp,hs,?_,?_⟩
    · exact fun ⟨q,u,hq,hu,hlt⟩ => hlt.not_ge (hmax q u hq hu)
    · rintro ⟨q,u,hq,hu,rfl,hf⟩
      exact (fall_iff hX hp hq).mpr (h.2 q (win_iff.mpr ⟨hq,_,hu,hmax⟩)) hf
  · rintro ⟨s,hp,hs,hbest,hfall⟩
    have hmax : ∀ q u, slab 0 T X q → scored (Free site offer) q u → u ≤ s :=
      fun q u hq hu => le_of_not_gt fun h => hbest ⟨q,u,hq,hu,h⟩
    refine ⟨win_iff.mpr ⟨hp,s,hs,hmax⟩,fun q hw => ?_⟩
    obtain ⟨hq,u,hu,hm⟩ := win_iff.mp hw
    exact (fall_iff hX hp hq).mp fun hf =>
      hfall ⟨q,u,hq,hu,le_antisymm (hmax q u hq hu) (hm p s hp hs),hf⟩

lemma inspect_chosen {E : AxisZ → History → Prop}
    (h : ∀ p, Diameter.Observed id p → Visible id (fun X => E X (p X))) :
    Visible id (fun X => ∃ p, Chosen T site offer right X p ∧ E X p) := by
  have H : Visible id (fun X => ∃ p s, slab 0 T X p ∧ scored (Free site offer) p s ∧
      ((¬ ∃ q u, slab 0 T X q ∧ scored (Free site offer) q u ∧ s < u) ∧
       ¬ ∃ q u, slab 0 T X q ∧ scored (Free site offer) q u ∧ u = s ∧ Fall right T X p q) ∧
      E X p) := by
    refine inspect_free fun p s hp hs =>
      (Visible.and (Visible.neg ?_) (Visible.neg ?_)).and (h p hp)
    · exact inspect_free fun _ _ _ hu => Visible.of_meas (measurableSet_lt hs hu)
    · exact inspect_free fun _ _ hq hu =>
        (Visible.of_meas (measurableSet_eq_fun hu hs)).and (inspect_fall hp hq)
  refine H.congr fun X hX => exists_congr fun p => ?_
  rw [chosen_iff (X := X) hX]
  constructor
  · rintro ⟨s,hp,hs,hb,he⟩
    exact ⟨⟨s,hp,hs,hb⟩,he⟩
  · rintro ⟨⟨s,hp,hs,hb⟩,he⟩
    exact ⟨s,hp,hs,hb,he⟩

end TetrominoDeposition.Sh.Upright.Trace.Meet
