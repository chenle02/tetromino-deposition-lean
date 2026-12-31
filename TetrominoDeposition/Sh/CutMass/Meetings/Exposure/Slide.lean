/- Le Chen. V.1. Moving the winning path to a positive time slab. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Exposure.Choice
public import TetrominoDeposition.Shells.HistoryJoin.Slide

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Exposure

open Graphical (Time Counts Clocks)
open Shells Shells.Diameter Shells.Selected
open Cell (AxisZ Tag RecordZ stored)
open Anchor (Sources fromList pay)
open SlabCost (cost)
universe u

open PanelShift
open HistoryJoin (slide_layer slide_required time_mono)
open Anchor (pre post extreme path axis)
variable {X Y : AxisZ} {p q : History} {a b : Layer} {l m r : ℝ} {T : Time}
  {n : Counts} {A : Sources} {right : Bool}

/-- Version of HistoryJoin.slide_connected retaining the actual history. -/
lemma shift_path (h : ∀ t ∈ Icc l m, ∀ z, Launch X t z ↔ Launch Y (t+r) z)
    (ha : l ≤ time a) (hb : time b ≤ m) (hp : p.Across X none a b) :
    (carry r p).Across Y none (slide r a) (slide r b) := by
  obtain ⟨⟨h₁,h₂,h₃,h₄,h₅,h₆⟩,rfl,rfl⟩ := hp
  refine ⟨⟨slide_layer h₁,slide_layer h₂,slide_le.mpr h₃,carry_ordered r h₄,
    ?_,?_⟩,rfl,rfl⟩
  · intro d hd
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hok,hu,z,hl,hz⟩ := h₅ c hc
    refine ⟨hok,slide_le.mpr hu,slide r z,slide_le.mpr hl,?_⟩
    rw [carry_site]
    exact slide_required h (ha.trans (time_mono hl)) ((time_mono hu).trans hb) hz
  · intro c d z hc hd hq
    have h₇ : p.first ≤ slide (-r) c := lower_pull hc
    have h₈ : slide (-r) d ≤ p.last := upper_pull hd
    have hback : ∀ t ∈ Icc (l+r) (m+r), ∀ z, Launch Y t z ↔ Launch X (t+-r) z := by
      intro t ht z
      have := h (t+-r) ⟨by linarith [ht.1],by linarith [ht.2]⟩ z
      rw [neg_add_cancel_right] at this
      exact this.symm
    have hq' := slide_required (r := -r) hback
      (by have : l ≤ time c + -r := ha.trans (time_mono h₇); linarith)
      (by have : time d + -r ≤ m := (time_mono h₈).trans hb; linarith) hq
    have he : (carry r p).site c = p.site (slide (-r) c) := by
      rw [← carry_site r p,slide_undo]
    rw [he] at hq'
    obtain ⟨g,hg,hg',hz⟩ := h₆ _ _ z h₇ h₈ hq'
    refine ⟨entry r g,List.mem_map.mpr ⟨g,hg,rfl⟩,?_,hz⟩
    change slide r g.post = d
    rw [hg',slide_undo]

lemma shift_offer {w : ℝ} (r : ℝ) (h : fromList A p w) : fromList A (carry r p) w := by
  obtain ⟨i,hi,hv⟩ := h
  refine ⟨i,hi,?_⟩
  simpa only [pay,carry,List.length_map] using hv

lemma back_on (hc : (carry r p).On none a) : p.On none (slide (-r) a) :=
  ⟨slide_layer hc.1, lower_pull hc.2.1, upper_pull hc.2.2⟩

lemma back_site (r : ℝ) (p : History) (a : Layer) :
    (carry r p).site a = p.site (slide (-r) a) := by
  rw [← carry_site r p,slide_undo]

def Align (T : Time) (n : Counts) (X : AxisZ) : Prop :=
  ∀ t ∈ Icc 0 (T:ℝ), ∀ z, Launch X t z ↔ Launch (axis n) (t + -(T:ℝ)) z

lemma Align.back (h : Align T n X) :
    ∀ t ∈ Icc (-(T:ℝ)) 0, ∀ z, Launch (axis n) t z ↔ Launch X (t + T) z := by
  intro t ht z
  have e := h (t+T) ⟨by linarith [ht.1],by linarith [ht.2]⟩ z
  rw [add_neg_cancel_right] at e
  exact e.symm

lemma Align.up (h : Align T n X) (hp : path n (pre T) (post 0) p) :
    slab 0 T X (carry T p) := by
  have h₁ := shift_path h.back le_rfl (show time (post 0) ≤ 0 by simp [post,after,time]) hp
  simpa only [slab,pre,post,slide_before,slide_after,NNReal.coe_zero,neg_zero,neg_add_cancel] using h₁

lemma Align.down (h : Align T n X) (hp : slab 0 T X p) :
    path n (pre T) (post 0) (carry (-(T:ℝ)) p) := by
  have h₁ := shift_path h le_rfl (show time (after (0+T)) ≤ (T:ℝ) by
    change (0:ℝ)+T ≤ (T:ℝ); simp) hp
  simpa only [path,pre,post,slide_before,slide_after,NNReal.coe_zero,neg_zero,zero_add,
    add_neg_cancel] using h₁

lemma Align.select (h : Align T n X) (hp : extreme n A (pre T) (post 0) right p) :
    picked T A right X (carry T p) := by
  obtain ⟨s,hl,hs⟩ := hp.1.2
  have hm : IsGreatest {v | ∃ q, slab 0 T X q ∧ fromList A q v} s := by
    refine ⟨⟨_,h.up hp.1.1,shift_offer _ hl⟩,?_⟩
    rintro w ⟨q,hq,hw⟩
    exact hs.2 ⟨_,h.down hq,shift_offer _ hw⟩
  refine ⟨⟨h.up hp.1.1,s,shift_offer _ hl,hm⟩,?_⟩
  rintro q ⟨hq,w,hw,hmax⟩ c hc
  have he := hmax.unique hm
  subst w
  have hh := hp.2 _ ⟨h.down hq,s,shift_offer _ hw,hs⟩ _ (back_on hc)
  unfold LeadsAt
  rw [back_site]
  rw [carry_site] at hh
  exact hh

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Exposure
