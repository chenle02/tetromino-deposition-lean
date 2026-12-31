/-
Le Chen. T:sh-order, I14. The join of L:sh-i14 for the bar. Book, Chapter 20; the clocks.
-/
module

public import TetrominoDeposition.Sh.UprightJoinTarget
public import TetrominoDeposition.Sh.SquareMatch.ClockSpace

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh

universe u

/-- The square's clocks. No payment occurs in the space or in its law. -/
theorem Upright.Matching.clockSpace : Upright.Matching.ClockSpace := SquareMatch.clockSpace

open Upright.Matching
open Upright.MixedAssembly (scales exchangeData)
open Shells.Variables (Scales)

/-- W1–W3, J1 and J2 on one clock space, for the values of x and every
choice of ρ, ζ and a in the range. R1 is kept for J3. -/
theorem Upright.Matching.exchanges_of {S : Scales} {g : ℝ → ℝ}
    (x : Upright.MixedAssembly.CutData.{u} S g) (ph : S.Physical g) (speed : Upright.Speed.{u} g) (space : ClockSpace)
    (cross : UprightCrossings.{u}) (w1 : UprightChanges.{u}) (w2 : UprightReconstruct.{u})
    (w3 : UprightMatched.{u}) (j1 : UprightFirst.{u}) (j2 : UprightCreation.{u})
    (ρ ζ a : ℝ) (hr : Range S x.c₁ ρ ζ a) :
    Upright.Refill.Positive.{u} S ρ ζ x.b₀ ∧ Exchanges S x.b₀ ρ ζ a := by
  obtain ⟨M,hM⟩ := space
  have p := uprightPaths.{u}
  have hg := speed.2.2.1
  have changes := w1.changes S g ph x.path.read x.path.extract fun d D δ H e η q =>
    (cross p S g ph speed x.path.support x.path.costs x.path.force
      x.path.read x.path.extract x.path.kernels d D δ H e η q).2
  have equal := w3.arrays p x.units S g ph hg (w2 p x.units S g ph hg)
  have pos := x.positive ph ρ ζ hr.1.1 hr.1.2 hr.2.1.1 hr.2.1.2
  have r : ρ ∈ Ioo 0 (1/2) := ⟨hr.1.1,(lt_min_iff.mp hr.1.2).1⟩
  obtain ⟨B,hS,hb,rfl,rfl,rfl,hG,hU,hm⟩ := w3.input p x.units S g ph hg changes
    (w1.lines p x.units S g ph hg) equal x.path.swaps x.P₅ x.P_pos x.mass x.b₀ x.cap_gt ρ ζ a
    r hr.2.1 hr.2.2 pos (x.meetings ph hg ρ ζ hr.1.1 hr.1.2 hr.2.1.1 hr.2.1.2) M hM
  subst hS
  have hb₀ : 0 < B.b₀ := hb ▸ x.P_pos.trans x.cap_gt
  have first := j1 p x.comparison M B g hM ph hG hb₀ r hr.2.1 hr.2.2 hU.1
  exact ⟨pos,M,B,rfl,hb,rfl,rfl,rfl,hM,hG,first,
    j2 p x.units x.comparison M B g hM ph hG hb₀ r hr.2.1 hr.2.2 hU first hm⟩

/-- The join. J3 is applied at the values of exchangeData. -/
theorem uprightDeterminant : UprightDeterminant.{u} := by
  intro space cross w1 w2 w3 j1 j2 j3 flat inv early sharp
  let s := scales flat inv
  let x := exchangeData flat inv early sharp
  exact (j3 x.units s.S s.g s.physical x.P₅ x.mass x.c₁ x.c_pos x.free x.b₀ x.P_pos x.cap_gt
    x.cap (exchanges_of x s.physical s.speed space cross w1 w2 w3 j1 j2)).2.2

end TetrominoDeposition.Sh
