/-
Le Chen. I10i V.2. Read all scored paths on the slab. Book, Chapter 20. Adapts
Shells.Diameter.SeeScore to the bar.
-/
module

public import TetrominoDeposition.Sh.UprightMeetingsTarget
public import TetrominoDeposition.Shells.Selected.Inspect

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Cell (AxisZ)
open Shells
open Diameter (slab Visible Script readHistory readSet readHistory_iff readHistory_valid)

variable {m : ℕ} {site : Fin m → ℤ} {offer : Fin m → ℝ} {T : ℝ}

/-- Times may depend on the axis. The script fixes all tags and moves,
so it also fixes the payment in book units. -/
private lemma script_pay (a b : Layer) (k : Script) :
    Measurable (fun X => pay (readHistory a b k X)) := by
  simp only [pay, Bar.historyReward, readHistory, List.map_map, Function.comp_def,
    Diameter.readDecision, Bar.actionReward]
  exact measurable_const

private lemma script_obs (a b : Layer) (k : Script) :
    Diameter.Observed id (readHistory a b k) :=
  ⟨Diameter.read_start a b k, Diameter.read_finish a b k,
    (measurable_of_countable (fun j : ℤ => (j : ℝ))).comp (Diameter.read_reward a b k),
    fun _ hc => Diameter.read_site a b k hc⟩

/-- Quantify over entries as well as scripts, retaining all offers at a repeated site. -/
lemma inspect_free {E : AxisZ → History → ℝ → Prop}
    (h : ∀ p s, Diameter.Observed id p → Measurable s → Visible id (fun X => E X (p X) (s X))) :
    Visible id (fun X => ∃ p s, slab 0 T X p ∧ scored (Free site offer) p s ∧ E X p s) := by
  let a := before 0
  let b := after (0+T)
  have H : Visible id (fun X => ∃ k, X ∈ readSet a b k ∧
      ∃ i, site i = (readHistory a b k X).start ∧
        E X (readHistory a b k X) (offer i + pay (readHistory a b k X))) := by
    refine Visible.ex fun k =>
      (Visible.of_meas (Diameter.readSet_meas a b k)).and (Visible.ex fun i => ?_)
    exact (Visible.of_meas (measurableSet_eq_fun measurable_const (Diameter.read_start a b k))).and
      (h _ _ (script_obs a b k) (measurable_const.add (script_pay a b k)))
  refine H.congr fun X hX => ⟨?_,?_⟩
  · rintro ⟨k,hk,i,hi,he⟩
    exact ⟨_,_,readHistory_valid hX hk,
      ⟨offer i,⟨offer i,0,⟨i,hi,rfl⟩,rfl,(add_zero _).symm⟩,rfl⟩,he⟩
  · rintro ⟨p,s,hp,⟨u,hu,rfl⟩,he⟩
    obtain ⟨i,hi,rfl⟩ := (Diameter.Layout.price_iff (l := .free site) (r := offer)
      (x := p.start) (y := p.finish) (s := u)).mp hu
    obtain ⟨k,hk,rfl⟩ := (readHistory_iff hX).mp hp
    exact ⟨k,hk,i,hi,he⟩

end TetrominoDeposition.Sh.Upright.Trace.Meet
