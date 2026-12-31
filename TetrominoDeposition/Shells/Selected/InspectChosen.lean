/-
Le Chen. The event of observing a chosen path with given properties. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Inspect

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (Visible Layout LayerRead Probe probe probe_read probe_pair slab_on
  layer_const maximum_iff maximum_unique)

variable {m : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ} {right : Bool}
  {T v a t : ℝ} {X : AxisZ} {p q : History} {L : Test}

lemma chosen_iff (hX : RegularAxis X) {s : ℝ}
    (hs : Maximum (slab 0 T X) (Free site r) ↑s) :
    Chosen T site r right X p ↔
      Scores (slab 0 T X) (Free site r) p s ∧
      ¬ ∃ q u, Scores (slab 0 T X) (Free site r) q u ∧ u = s ∧ Fall right T X p q := by
  constructor
  · intro h
    refine ⟨(winner_score hs).mp h.1,?_⟩
    rintro ⟨q,u,hq,rfl,hf⟩
    exact (fall_iff hX (chosen_slab h) hq.1).mpr
      (h.2 q ((winner_score hs).mpr hq)) hf
  · rintro ⟨hp,hn⟩
    refine ⟨(winner_score hs).mpr hp,fun q hq => ?_⟩
    have hw := (winner_score hs).mp hq
    exact (fall_iff hX hp.1 hw.1).mp fun hf => hn ⟨q,s,hw,rfl,hf⟩

lemma inspect_chosen {E : AxisZ → History → Prop}
    (h : ∀ p, Diameter.Observed id p → Visible id (fun X => E X (p X))) :
    Visible id (fun X => ∃ p, Chosen T site r right X p ∧ E X p) := by
  let l := Layout.free site
  have H : Visible id (fun X => ∃ s : ℝ, Maximum (slab 0 T X) (l.price r) ↑s ∧
      ∃ p u, Scores (slab 0 T X) (l.price r) p u ∧ u = s ∧
        (¬ ∃ q w, Scores (slab 0 T X) (l.price r) q w ∧ w = s ∧ Fall right T X p q) ∧
        E X p) := by
    refine Visible.maximum measurable_id (r := fun _ => r) measurable_const fun s hs =>
      Visible.score measurable_id (r := fun _ => r) measurable_const fun p u hp hu =>
      (Visible.of_meas (measurableSet_eq_fun hu hs)).and (Visible.and (Visible.neg ?_) (h p hp))
    refine Visible.score measurable_id (r := fun _ => r) measurable_const fun q w hq hw =>
      (Visible.of_meas (measurableSet_eq_fun hw hs)).and (inspect_fall hp hq)
  refine H.congr fun X hX => ⟨?_,?_⟩
  · rintro ⟨s,hs,p,u,hp,rfl,hn,he⟩
    exact ⟨p,(chosen_iff hX hs).mpr ⟨hp,hn⟩,he⟩
  · rintro ⟨p,hp,he⟩
    obtain ⟨s,_,hs,_,_⟩ := hp.1
    obtain ⟨hu,hn⟩ := (chosen_iff hX hs).mp hp
    exact ⟨s,hs,p,s,hu,rfl,hn,he⟩

end TetrominoDeposition.Shells.Selected
