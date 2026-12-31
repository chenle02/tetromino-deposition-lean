/-
Le Chen. Proof: a close pair of paths of the film moves with the
launches, so its probability does not depend on the start of the window. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Interior.Shift
public import TetrominoDeposition.Shells.Interior.Proximity
import TetrominoDeposition.Shells.HistoryJoin.Slide
import TetrominoDeposition.Shells.PanelShift.Launches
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
open Shells.HistoryJoin (slide_layer)

universe v

section Pair

variable {X Y : AxisZ} {a t r y w d v h : ℝ} {p q : History}

lemma carry_on {c : Layer} (hc : (carry r p).On none c) : p.On none (slide (-r) c) :=
  ⟨slide_layer hc.1, lower_pull hc.2.1, upper_pull hc.2.2⟩

lemma carry_at (p : History) (c : Layer) : (carry r p).site c = p.site (slide (-r) c) := by
  rw [← carry_site r p, slide_undo]

lemma carry_cost : (carry r p).cost v = p.cost v := by
  rw [History.cost, History.cost, carry_reward, carry_duration]

lemma pair_sub (hf : Follows a t r X Y) (hp : ClosePair v a t y w d h X) :
    ClosePair v (a+r) t y w d h Y := by
  obtain ⟨p, q, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hp
  refine ⟨carry r p, carry r q, carry_slab hf h₁, h₂, carry_cost.trans_le h₃, carry_slab hf h₄,
    h₅, carry_cost.trans_le h₆, ?_, ?_⟩
  · rintro c ⟨hc, hd, he⟩
    rw [carry_at, carry_at] at he
    exact h₇ _ ⟨carry_on hc, carry_on hd, he⟩
  · intro c hc hd
    rw [carry_at, carry_at]
    exact h₈ _ (carry_on hc) (carry_on hd)

lemma pair_iff (hf : Follows a t r X Y) :
    ClosePair v a t y w d h X ↔ ClosePair v (a+r) t y w d h Y := by
  refine ⟨pair_sub hf, fun hp => ?_⟩
  have := pair_sub hf.back hp
  rwa [add_neg_cancel_right] at this

end Pair

/-- An event that moves with the launches of the window has the same probability at every start. -/
theorem event_shift {S : Type v} [MeasurableSpace S] {X : Diagram S} (D : FilmData X) {t : ℝ}
    (Φ : ℝ → AxisZ → Prop)
    (hΦ : ∀ (b r : ℝ) (Y Z : AxisZ), Follows b t r Y Z → (Φ b Y ↔ Φ (b+r) Z)) (a : ℝ)
    (hr : ∃ E, Reads (Φ (-t)) E) :
    (X.law.prod X.law).real {ω | Φ a (film X ω)} =
      (X.law.prod X.law).real {ω | Φ (-t) (film X ω)} := by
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
  have e1 : {ω | Φ a (film X ω)} =ᵐ[X.law.prod X.law]
      (fun ω => K (a+t) 0 (film X ω)) ⁻¹' A := by
    filter_upwards [hsup, hq] with ω hω hq'
    have hk := hK (a+t) 0 _ hω.1
    have key : Follows a t (-(a+t)) (film X ω) (K (a+t) 0 (film X ω)) := by
      rintro s hs ⟨i, e⟩
      rw [hk.2, add_zero, neg_add_cancel_right]
      refine ⟨fun h => ⟨fun h0 => hq' (i, e) ?_, h⟩, fun h => h.2⟩
      rwa [show s = a+t by linarith] at h
    have he := hΦ a _ _ _ key
    rw [show a + -(a+t) = -t by ring] at he
    exact he.trans (hA.2 _ hk.1).symm
  have e2 : (film X) ⁻¹' A =ᵐ[X.law.prod X.law] {ω | Φ (-t) (film X ω)} := by
    filter_upwards [hsup] with ω hω
    exact hA.2 _ hω.1
  rw [measureReal_congr e1, ← measureReal_congr e2, measureReal_def, measureReal_def,
    ← Measure.map_apply hf hA.1, hmu, ← mp.measure_preimage hA.1.nullMeasurableSet, ← hmu,
    Measure.map_apply hf (mp.measurable hA.1)]
  rfl

end TetrominoDeposition.Mix.Interior
