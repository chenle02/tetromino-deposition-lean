/-
Le Chen. The clause `Patch.Windows` of the Patch at one radius: equal signatures at
working windows give equal weights, for the pair of exteriors and for a change of the
exterior. Book, Chapter 16 (L:tt-windows).
-/
module

public import TetrominoDeposition.Exchange.Radii.Patch

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Cell (AxisZ Horizon)
open Graphical (Counts)
open Match (hole windows)

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {N : Clock → Counts} {B : Clock → Cell.Bits}
  {l : Bool → Ordered.Offers} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs} {good : Set Clock}
  {μ : Measure Clock} {τ : Measure Cut} {b c : Horizon} {V : WindowPair} {L : ℝ}

/-- At working windows the test of X06 holds, and `sign` is the signature of the system. -/
lemma work_passes [IsProbabilityMeasure μ] (hF : Fine N B A good) (hC : Translates C)
    (op : Operations C A G swap fill) {z : Pairs} {k i : Bool}
    (h : Work C A N B l good G V L μ swap fill b c z k i) :
    Passes C A N B l swap c good V L z k i ∧ sign C A N B l good G V μ swap fill b c z k i =
      some (signatureOf V (placed C A N B l swap c z k i)) := by
  refine ⟨pass_works hF hC op h.1, (sign_held h.2).trans ?_⟩
  unfold Signed
  rw [ite_eq_left h.1.1]
  rfl

/-- The clause `Patch.Windows`, for the weights of the physical family at the size n. -/
theorem patch_windows [IsProbabilityMeasure μ] {α ζ g b₀ : ℝ} {W : ℕ → ℝ}
    {bad : ℕ → Ordered.Offers → Set (Cut × Clock)} {n : ℕ} {S : Shells.Variables.Scales}
    {r D h w : ℝ} {R : Type} {ch : Clock × Clock → R → Clock × Clock}
    {shell outer guard ready paths options : Set Pairs} (hC : Translates C)
    (hA : A = (priceFamily N B α W ζ g good).N n) (hF : Fine N B A good)
    (op : Operations C A G swap fill) (law : OperationLaws C A G swap fill μ τ)
    (hL : 0 < Real.log (2+n) ^ b₀) (hr : 0 < r) (h0 : 0 < h) (hh : h ≤ 1)
    (hD : 0 ≤ D * S.W r) :
    let q := weights N B μ α ζ g b₀ W good bad n l
    (patch hC A N B l good G μ swap fill q S r D h w (Real.log (2+n) ^ b₀) ch shell outer guard
      ready paths options).Windows (Ordered.jointLaw τ μ) q := by
  subst hA
  intro q
  constructor
  · filter_upwards [law.full] with x hx i h1 h2 h3
    obtain ⟨p1, s1⟩ := work_passes hF hC op h1
    obtain ⟨p2, s2⟩ := work_passes hF hC op h2
    have h4 := s1.symm.trans (h3.trans s2)
    exact pair_weights hC op hL hr h0 hh hD hx i p1 p2 (Option.some.inj h4)
  · intro x y i h1 h2 h3 h4
    obtain ⟨p1, s1⟩ := work_passes hF hC op h1
    obtain ⟨p2, s2⟩ := work_passes hF hC op h2
    have h5 := s1.symm.trans (h4.trans s2)
    refine change_weights (V := windows S r D h w) (swap := swap) (c := hole S r D 1) hL
      (mul_pos h0 hr) (mul_pos h0 hr) rfl p1 p2 ?_ (Option.some.inj h5)
    simp only [placed_self]
    exact h3

end TetrominoDeposition.Exchange.Radii
