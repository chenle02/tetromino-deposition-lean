/- Le Chen. One additive constant per entry class, one for all exits. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Exchange

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Exchange.Match (Bounds Radii Sizes)
variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'} {a : g.Last}
  {S : Scales} {v r D h R : ℝ} {s sk sl t : Board} {q qk ql : Bool → History}
  {b bk bl : Bool → ℝ}
  {X : AxisZ} {Q : Set (ℝ × Tag)} {σ a₀ a₁ : Fin 4 → ℝ} {z : Walk} {J : Bool}

open Shells.Variables (time_mono nearTime nearSite earlier before_layer after_layer
  on_first on_last before_after)
open Shells.CuttingPlanarity
open Refill (cost)

namespace Stage
variable (P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl)
include P

lemma arrays : Swap.Trial.Arrays (windows S r D h f.w) sl.base t.base := by
  let V := {i : ℤ | nearSite (f.w*S.W r) i}
  constructor
  · intro J
    have ho (i) (hi' : i ∈ V) : sl.base.entry (lo r h) J i ≠ ⊥ := by
      obtain ⟨_,_,ep,_⟩ := P.old_best J (.inl rfl) hi'
      rw [ep.entry]
      exact WithBot.coe_ne_bot
    have hn (i) (hi' : i ∈ V) : t.base.entry (lo r h) J i ≠ ⊥ := by
      obtain ⟨_,_,ep⟩ := P.new_best J (.inl rfl) hi'
      rw [ep.entry]
      exact WithBot.coe_ne_bot
    obtain ⟨x,hx⟩ := Match.shift_of_exchange ho hn (fun _ h₁ _ h₂ => P.entries J h₁ h₂)
    exact ⟨x,fun i hi' => ⟨ho i hi',hx i hi'⟩⟩
  have ho (i) (hi' : i ∈ V) : sl.base.exit (hi r h) i ≠ ⊥ := by
    obtain ⟨_,_,ep,_⟩ := P.old_best true (.inr rfl) hi'
    rw [ep.exit]
    exact WithBot.coe_ne_bot
  have hn (i) (hi' : i ∈ V) : t.base.exit (hi r h) i ≠ ⊥ := by
    obtain ⟨_,_,ep⟩ := P.new_best true (.inr rfl) hi'
    rw [ep.exit]
    exact WithBot.coe_ne_bot
  obtain ⟨x,hx⟩ := Match.shift_of_exchange ho hn (fun _ h₁ _ h₂ => P.exits h₁ h₂)
  exact ⟨x,fun i hi' => ⟨ho i hi',hx i hi'⟩⟩

theorem conclude {L : ℝ} (hL : 5*L ≤ a.τ*S.B r) :
    let V := windows S r D h f.w
    V.Fits t.base ∧ V.Catches t.base L ∧ Swap.Trial.Arrays V sl.base t.base ∧
      ∀ J, |t.best J - sk.best J - (∑ i, σ i)*S.B r| ≤ S.B r :=
  ⟨P.fit,P.catches hL P.best_lower,P.arrays,fun J => P.best_bounds J (P.best_lower J)⟩

end Stage

end TetrominoDeposition.Sh.SquareMatch.Join
