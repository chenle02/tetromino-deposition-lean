/-
Le Chen. Square V.3 Chapter 20. A crossing from a specified bin is a local increasing event.
The insertion uses the paid fill even at a moving decision.
-/
module

public import TetrominoDeposition.Sh.PanelBands.Box
public import TetrominoDeposition.Sh.PanelBands.Fill
public import TetrominoDeposition.Sh.PanelBands.Sample
public import TetrominoDeposition.Sh.CutMass.Free.Price
public import TetrominoDeposition.Shells.Diameter.SpliceCut

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace TetrominoDeposition.Sh.PanelBands
open Graphical Shells Shells.Interior
open Cell (AxisZ)
open Diameter (Region)
open Cuts.Parts.Supply.Free (instant_pay split_pay)

def Trial (v a b d : ℝ) (J I : Set ℤ) (X : AxisZ) : Prop :=
  ∃ p, BoxCrossing v a b d J X p ∧ p.start ∈ I

variable {a b d v : ℝ} {J I : Set ℤ} {X Y : AxisZ} {p : History} {D : Region}

lemma trial_read (v a b d : ℝ) (J I : Set ℤ) : ∃ A, Reads (Trial v a b d J I) A := by
  refine ⟨{X | ∃ i : Diameter.Script, X ∈ boxSet v a b d J i ∧ i.1 ∈ I},
    test_exists (fun i => (boxSet_meas _ _ _ _ _ i).inter (test_const (i.1 ∈ I))),
    fun X hX => ⟨?_,?_⟩⟩
  · rintro ⟨i,hi,hs⟩
    exact ⟨_,boxSet_sound hX hi,hs⟩
  · rintro ⟨p,hp,hs⟩
    obtain ⟨i,hi,rfl⟩ := (boxCrossing_iff hX).mp hp
    exact ⟨i,hi,hs⟩

lemma persist (hp : p.Across X none (before a) (after b)) (hc : p.Confined none J)
    (he : ∀ t ∈ Icc a b, ∀ z : Cell.Tag, z.1 ∈ J → (Launch X t z ↔ Launch Y t z)) :
    p.Across Y none (before a) (after b) := by
  apply Diameter.splice_persist hp
  intro t h₁ h₂ e
  apply he t ⟨Prod.Lex.monotone_fst _ _ h₁,Prod.Lex.monotone_fst _ _ h₂⟩
  exact hc _ ⟨.inl rfl,hp.2.1.trans_le h₁,
    ((Diameter.splice_before_lt_after t).le.trans h₂).trans_eq hp.2.2.symm⟩

lemma trial_local (ha : D.lo ≤ a) (hb : b ≤ D.hi) (hj : J ⊆ D.sites)
    {A : Set AxisZ} (hr : Reads (Trial v a b d J I) A) :
    D.Local (fun X => X ∈ A) := by
  have key : ∀ X Y, (∀ t ∈ Icc D.lo D.hi, ∀ z : Cell.Tag, z.1 ∈ D.sites →
      (Launch X t z ↔ Launch Y t z)) → Trial v a b d J I X → Trial v a b d J I Y := by
    rintro X Y he ⟨p,⟨⟨hp,hcost⟩,hc⟩,hi⟩
    refine ⟨p,⟨⟨persist hp hc fun t ht z hz => ?_,hcost⟩,hc⟩,hi⟩
    exact he t ⟨ha.trans ht.1,ht.2.trans hb⟩ z (hj hz)
  intro X Y hx hy he
  exact propext ((hr.2 X hx).trans (Iff.trans
    ⟨key X Y he,key Y X fun t ht z hz => (he t ht z hz).symm⟩ (hr.2 Y hy).symm))

lemma trial_increasing (hab : a < b) {A : Set AxisZ} (hr : Reads (Trial v a b d J I) A) :
    D.Increasing A := by
  intro X Y hx hy t _ z _ _ hn ha
  obtain ⟨p,⟨⟨hp,hd⟩,hc⟩,hi⟩ := (hr.2 _ hx).mp ha
  have hl := loose_of_across hp
  have hl' : Loose Y a b p := by
    refine ⟨hl.first,hl.last,hl.order,fun e he => ?_⟩
    obtain ⟨ha',hb,hs,u,hu,hw,hx'⟩ := hl.action e he
    exact ⟨ha',hb,hs,u,hu,hw,(hn _ _).mpr (.inl hx')⟩
  obtain ⟨q,hq,hs,he,hw⟩ := square_fill hl' hy hab
  refine (hr.2 _ hy).mpr ⟨q,⟨⟨hq,le_trans ?_ hd⟩,?_⟩,hs.symm ▸ hi⟩
  · rw [Refill.cost,Refill.cost,History.duration,History.duration,hp.2.1,hp.2.2,hq.2.1,hq.2.2]
    exact sub_le_sub_left (Nat.cast_le (α := ℝ) |>.mpr hw) _
  · intro c h
    rw [he]
    apply hc
    simpa only [History.On,hq.2.1,hq.2.2,hp.2.1,hp.2.2] using h

/-- A sample of the closed band loses at most the final instant when
compared with the pre-to-pre loss input, even at a launch. -/
lemma panel_of_box (hp : BoxCrossing v a b d J X p) (hab : a ≤ b) :
    ∃ q : History, q.Across X none (before a) (before b) ∧ q.start = p.start ∧
      SlabCost.cost v q ≤ d + 2 := by
  obtain ⟨⟨⟨hv,hf,hl⟩,hd⟩,_⟩ := hp
  have cut := CuttingPlanarity.cutting X
  have ha : p.On none (before b) := ⟨.inl rfl,hf.trans_le (Selected.before_mono hab),
    (Diameter.splice_before_lt_after b).le.trans_eq hl.symm⟩
  have h₁ := Variables.cut_endpoints cut hv (Variables.on_first hv) ha ha.2.1
  have h₂ := Variables.cut_endpoints cut hv ha (Variables.on_last hv) ha.2.2
  refine ⟨_,⟨h₁.1.1,hf,rfl⟩, (Diameter.splice_start cut hv).symm,?_⟩
  have hr := (instant_pay h₂.1.1 (by rw [h₂.1.2.1,h₂.1.2.2,hl]; rfl) v).2
  change SlabCost.cost v p ≤ d at hd
  linarith only [split_pay cut hv ha v,hd,(abs_le.mp hr).1]

end TetrominoDeposition.Sh.PanelBands
