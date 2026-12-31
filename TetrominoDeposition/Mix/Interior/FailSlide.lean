/-
Le Chen. Proof: the failure of the cylinder experiment moves with the
launches, so its probability at given prices does not depend on the start of the window. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Interior.Slide
public import TetrominoDeposition.Shells.Interior.Cylinder
import TetrominoDeposition.Shells.Interior.CylFail
import TetrominoDeposition.Shells.HistoryJoin.Slide
import TetrominoDeposition.Shells.PanelShift.Launches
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

section Fail

variable {X Y : AxisZ} {a t r y W w b h l : ℝ} {p q : History} {m : ℕ}
  {ends : Fin m → ℤ × ℤ} {ρ : Fin m → ℝ}

lemma on_carry {c : Layer} (hc : p.On none c) : (carry r p).On none (slide r c) :=
  ⟨slide_layer hc.1, slide_le.mpr hc.2.1, slide_le.mpr hc.2.2⟩

lemma confined_carry {J : Set ℤ} (hp : p.Confined none J) : (carry r p).Confined none J := by
  intro c hc
  rw [carry_at]
  exact hp _ (carry_on hc)

lemma scores_cyl (hf : Follows a t r X Y) {f : Price} {s : ℝ}
    (hp : Scores (Confined a t y W X) f p s) :
    Scores (Confined (a+r) t y W Y) f (carry r p) s := by
  obtain ⟨⟨hp, hc⟩, u, hu, rfl⟩ := hp
  refine ⟨⟨carry_slab hf hp, confined_carry hc⟩, u, ?_, by rw [carry_reward]⟩
  rw [carry_finish]
  exact hu

lemma cyl_carry (hf : Follows a t r X Y) (f : Price) :
    {s | ∃ p, Scores (Confined a t y W X) f p s} =
      {s | ∃ p, Scores (Confined (a+r) t y W Y) f p s} := by
  ext s
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨_, scores_cyl hf hp⟩
  · rintro ⟨p, hp⟩
    have := scores_cyl hf.back hp
    rw [add_neg_cancel_right] at this
    exact ⟨_, this⟩

lemma retained_carry (hf : Follows a t r X Y) (hp : Retained a t y W w b ends ρ X p) :
    Retained (a+r) t y W w b ends ρ Y (carry r p) := by
  obtain ⟨⟨e, ⟨z, s, hm, hs, he⟩, hd⟩, hc⟩ := hp
  refine ⟨⟨e, ⟨z, s, ?_, scores_cyl hf hs, he⟩, hd⟩, confined_carry hc⟩
  rw [Maximum] at hm ⊢
  rw [← cyl_carry hf]
  exact hm

lemma fail_sub (hf : Follows a t r X Y) (hp : Fail a t y W w b h l ends ρ X) :
    Fail (a+r) t y W w b h l ends ρ Y := by
  obtain ⟨p, q, hp, hq, hn⟩ := hp
  refine ⟨_, _, retained_carry hf hp, retained_carry hf hq, fun ⟨h₁, h₂⟩ => hn ⟨?_, ?_⟩⟩
  · intro c hc hd
    have := h₁ _ (on_carry (r := r) hc) (on_carry (r := r) hd)
    rwa [carry_site, carry_site] at this
  · intro x z hx hz hl
    obtain ⟨c, hc, ho, ho', he⟩ := h₂ (x+r) (z+r) (by linarith) (by linarith) (by linarith)
    rw [carry_at, carry_at] at he
    refine ⟨slide (-r) c, ?_, carry_on ho, carry_on ho', he⟩
    change time c + -r ∈ _
    exact ⟨by linarith [hc.1], by linarith [hc.2]⟩

lemma fail_iff (hf : Follows a t r X Y) :
    Fail a t y W w b h l ends ρ X ↔ Fail (a+r) t y W w b h l ends ρ Y := by
  refine ⟨fail_sub hf, fun hp => ?_⟩
  have := fail_sub hf.back hp
  rwa [add_neg_cancel_right] at this

end Fail

/-- The failure at given prices has the same probability at every start. -/
theorem fail_shift {S : Type v} [MeasurableSpace S] {X : Diagram S} (D : FilmData X)
    {t y W w b h l : ℝ} (hl : 0 < l) {m : ℕ} (ends : Fin m → ℤ × ℤ) (ρ : Fin m → ℝ) (a : ℝ) :
    (X.law.prod X.law).real {ω | Fail a t y W w b h l ends ρ (film X ω)} =
      (X.law.prod X.law).real {ω | Fail (-t) t y W w b h l ends ρ (film X ω)} := by
  refine event_shift D (fun s Z => Fail s t y W w b h l ends ρ Z)
    (fun _ _ _ _ hF => fail_iff hF) a ?_
  obtain ⟨A, hA, ha⟩ := cyl_visible_fail (a := -t) (T := t) (y := y) (W := W) (w := w) (b := b)
    (h := h) (e := ends) hl
  exact ⟨{Z | (ρ, Z) ∈ A}, hA.preimage measurable_prodMk_left, fun Z hZ => ha (ρ, Z) hZ⟩

end TetrominoDeposition.Mix.Interior
