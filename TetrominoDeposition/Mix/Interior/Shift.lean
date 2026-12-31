/-
Le Chen. Proof: the middle sites of near-best pairs move with the
launches, so the probability of an event about them does not depend on the start of the
window. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Interior.Setting
public import TetrominoDeposition.Shells.Interior.Own
public import TetrominoDeposition.Shells.PanelShift.Records
import TetrominoDeposition.Shells.HistoryJoin.Slide
import TetrominoDeposition.Shells.AxisShift.Closure
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Interior

open Ages (Diagram)
open Cell (AxisZ)
open Shells
open Shells.Diameter (slab)
open Shells.Interior
open Shells.PanelShift
open Shells.HistoryJoin (slide_layer slide_required)

universe v

section Slide

variable {X Y : AxisZ} {a t r y w d : ℝ} {p : History}

/-- The launches of X in the closed window are those of Y, later by r. -/
def Follows (a t r : ℝ) (X Y : AxisZ) : Prop :=
  ∀ s ∈ Icc a (a+t), ∀ z, Launch X s z ↔ Launch Y (s+r) z

lemma Follows.back (h : Follows a t r X Y) : Follows (a+r) t (-r) Y X := by
  intro s hs z
  have := h (s+-r) ⟨by linarith [hs.1], by linarith [hs.2]⟩ z
  rw [neg_add_cancel_right] at this
  exact this.symm

lemma carry_slab (h : Follows a t r X Y) (hp : slab a t X p) : slab (a+r) t Y (carry r p) := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hf, hl⟩ := hp
  have ha : a ≤ time p.first := by rw [hf]; exact le_rfl
  have hb : time p.last ≤ a+t := by rw [hl]; exact le_rfl
  refine ⟨⟨slide_layer h₁, slide_layer h₂, slide_le.mpr h₃, carry_ordered r h₄, ?_, ?_⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    obtain ⟨hok, hu, z, hl, hz⟩ := h₅ c hc
    refine ⟨hok, slide_le.mpr hu, slide r z, slide_le.mpr hl, ?_⟩
    rw [carry_site]
    exact slide_required h (ha.trans (HistoryJoin.time_mono hl))
      ((HistoryJoin.time_mono hu).trans hb) hz
  · intro c e z hc hd hq
    have h₇ : p.first ≤ slide (-r) c := lower_pull hc
    have h₈ : slide (-r) e ≤ p.last := upper_pull hd
    have hq' := slide_required (r := -r) h.back
      (by have : a ≤ time c + -r := ha.trans (HistoryJoin.time_mono h₇); linarith)
      (by have : time e + -r ≤ a+t := (HistoryJoin.time_mono h₈).trans hb; linarith) hq
    have he : (carry r p).site c = p.site (slide (-r) c) := by
      rw [← carry_site r p, slide_undo]
    rw [he] at hq'
    obtain ⟨g, hg, hg', hz⟩ := h₆ _ _ z h₇ h₈ hq'
    refine ⟨entry r g, List.mem_map.mpr ⟨g, hg, rfl⟩, ?_, hz⟩
    change slide r g.post = e
    rw [hg', slide_undo]
  · change slide r p.first = _
    rw [hf, slide_before]
  · change slide r p.last = _
    rw [hl, slide_after, add_right_comm]

lemma carry_finish (r : ℝ) (p : History) : (carry r p).finish = p.finish := carry_site r p p.last

lemma carry_scores (h : Follows a t r X Y) {f : Price} {s : ℝ} (hp : Scores (slab a t X) f p s) :
    Scores (slab (a+r) t Y) f (carry r p) s := by
  obtain ⟨hp, u, hf, rfl⟩ := hp
  refine ⟨carry_slab h hp, u, ?_, by rw [carry_reward]⟩
  rw [carry_finish]
  exact hf

lemma scores_carry (h : Follows a t r X Y) (f : Price) :
    {s | ∃ p, Scores (slab a t X) f p s} = {s | ∃ p, Scores (slab (a+r) t Y) f p s} := by
  ext s
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨_, carry_scores h hp⟩
  · rintro ⟨p, hp⟩
    have := carry_scores h.back hp
    rw [add_neg_cancel_right] at this
    exact ⟨_, this⟩

lemma carry_own (h : Follows a t r X Y) (hp : Own a t y w d X p) :
    Own (a+r) t y w d Y (carry r p) := by
  obtain ⟨hi, hj, e, ⟨m, s, hm, hs, he⟩, hd⟩ := hp
  unfold Own
  rw [carry_finish]
  refine ⟨hi, hj, e, ⟨m, s, ?_, carry_scores h hs, he⟩, hd⟩
  rw [Maximum] at hm ⊢
  rw [← scores_carry h]
  exact hm

lemma mid_sub (h : Follows a t r X Y) : Mid a t y w d X ⊆ Mid (a+r) t y w d Y := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨_, carry_own h hp, ?_⟩
  rw [← carry_site r p, middle, middle, slide_before, add_right_comm]

lemma mid_eq (h : Follows a t r X Y) : Mid a t y w d X = Mid (a+r) t y w d Y := by
  refine (mid_sub h).antisymm ?_
  have := mid_sub (y := y) (w := w) (d := d) h.back
  rwa [add_neg_cancel_right] at this

end Slide

/-- An event about the middle sites of the film has the same probability at every start. -/
theorem mid_shift {S : Type v} [MeasurableSpace S] {X : Diagram S} (D : FilmData X)
    (Φ : Set ℤ → Prop) {t y w d : ℝ} (a : ℝ)
    (hr : ∃ E, Reads (fun Y => Φ (Mid (-t) t y w d Y)) E) :
    (X.law.prod X.law).real {ω | Φ (Mid a t y w d (film X ω))} =
      (X.law.prod X.law).real {ω | Φ (Mid (-t) t y w d (film X ω))} := by
  have := X.prob
  have hm := X.clocks
  have hs : Measurable (Cell.stored X.N X.B) := Cell.stored_meas hm
  have hf : Measurable (film X) := hs.prodMap hs
  have hsup := D.data.support
  have hq := D.quiet (a+t)
  rw [D.law, D.read] at hsup hq
  obtain ⟨K, -, hK, hP⟩ := axisShift.{v}
  have mp := (hP X.α S X.law X.N X.B hm (a+t) 0).1
  obtain ⟨A, hA⟩ := hr
  have hmu : (X.law.prod X.law).map (film X) =
      (X.law.map (Cell.stored X.N X.B)).prod (X.law.map (Cell.stored X.N X.B)) :=
    (Measure.map_prod_map X.law X.law hs hs).symm
  have e1 : {ω | Φ (Mid a t y w d (film X ω))} =ᵐ[X.law.prod X.law]
      (fun ω => K (a+t) 0 (film X ω)) ⁻¹' A := by
    filter_upwards [hsup, hq] with ω hω hq'
    have hk := hK (a+t) 0 _ hω.1
    have key : Follows a t (-(a+t)) (film X ω) (K (a+t) 0 (film X ω)) := by
      rintro s hs ⟨i, e⟩
      rw [hk.2, add_zero, neg_add_cancel_right]
      refine ⟨fun h => ⟨fun h0 => hq' (i, e) ?_, h⟩, fun h => h.2⟩
      rwa [show s = a+t by linarith] at h
    have he := mid_eq (y := y) (w := w) (d := d) key
    rw [show a + -(a+t) = -t by ring] at he
    change Φ (Mid a t y w d (film X ω)) ↔ _
    rw [he]
    exact (hA.2 _ hk.1).symm
  have e2 : (film X) ⁻¹' A =ᵐ[X.law.prod X.law]
      {ω | Φ (Mid (-t) t y w d (film X ω))} := by
    filter_upwards [hsup] with ω hω
    exact hA.2 _ hω.1
  rw [measureReal_congr e1, ← measureReal_congr e2, measureReal_def, measureReal_def,
    ← Measure.map_apply hf hA.1, hmu, ← mp.measure_preimage hA.1.nullMeasurableSet, ← hmu,
    Measure.map_apply hf (mp.measurable hA.1)]
  rfl

end TetrominoDeposition.Mix.Interior
