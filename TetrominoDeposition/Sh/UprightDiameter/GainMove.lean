/-
Le Chen. I10h IV.3, part C. A connection on the ordinary clocks that ends at time zero is
carried to the panel of the axis that ends at any real time. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightDiameter.GainRead
public import TetrominoDeposition.Sh.UprightMeet.Translate
public import TetrominoDeposition.Shells.PanelShift.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.Priced

open Shells PanelShift
open Cell (AxisZ)
open Interior (InBand)

variable {X Y : AxisZ} {p : History} {a b t v h : ℝ} {I J : Set ℤ}

/-- The carried history itself crosses the new panel. -/
lemma carry_panel (hl : ∀ s ∈ Ico 0 t, ∀ z, Launch X (a+s) z ↔ Launch Y (b+s) z)
    (hp : Diameter.panel a t X p) : Diameter.panel b t Y (carry (b-a) p) := by
  have hr : a+(b-a) = b := add_sub_cancel _ _
  have h1 : (carry (b-a) p).first = before b := by
    change slide (b-a) p.first = _
    rw [hp.2.1,slide_before,hr]
  have h2 : (carry (b-a) p).last = before (b+t) := by
    change slide (b-a) p.last = _
    rw [hp.2.2,carry_last,hr]
  refine ⟨⟨?_,?_,slide_le.mpr hp.1.2.2.1,carry_ordered _ hp.1.2.2.2.1,
    carry_correct hr hl hp,carry_complete hr hl hp⟩,h1,h2⟩
  · rw [h1]; exact .inl rfl
  · rw [h2]; exact .inl rfl

/-- A shift in time keeps the sites. -/
lemma carry_confined (r : ℝ) (hc : p.Confined none J) : (carry r p).Confined none J := by
  intro c h
  have k := Trace.Meet.translate_on (-r) h
  have e : carry (-r) (carry r p) = p := by
    have (x : Layer) : slide (-r) (slide r x) = x := by
      simpa using slide_undo (-r) x
    simp only [carry,List.map_map]
    rcases p with ⟨x,y,i,l⟩
    simp only [this]
    congr 1
    refine (List.map_congr_left fun d _ => ?_).trans (List.map_id l)
    simp only [Function.comp_apply,PanelShift.entry,this,id]
  rw [e] at k
  have s := hc _ k
  rwa [← carry_site r p,slide_undo] at s

/-- The gain in a box moves from the ordinary clocks to the axis. -/
lemma gain_moves {n : Graphical.Counts}
    (hl : ∀ s : ℝ, s ≤ a+t → ∀ z, Launch X s z ↔ Launch (Anchor.axis n) (s + -(a+t)) z)
    (hg : boxGain v h (before (-t)) (before 0) I J n) : Joined a t v (-h) I J X := by
  intro i hi j hj
  obtain ⟨p,hp,hs,hf,hc,hr⟩ := hg i hi j hj
  have hq : Diameter.panel (-t) t (Anchor.axis n) p := by
    unfold Diameter.panel
    rw [neg_add_cancel]
    exact hp
  have hm := carry_panel (b := a) (Y := X) (fun s hs z => by
    rw [hl (a+s) (by linarith [hs.2]),show a+s+-(a+t) = -t+s by ring]) hq
  refine ⟨_,⟨hm,carry_confined _ hc⟩,hs,(carry_site _ p p.last).trans hf,?_⟩
  rw [cost,carry_duration,Trace.Meet.translate_pay]
  exact hr

end TetrominoDeposition.Sh.Upright.Priced
