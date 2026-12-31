/- Le Chen. Fixed data before choosing the extra test probability. -/
module

public import TetrominoDeposition.Sh.SquareMatch.Assembly.Tests
public import TetrominoDeposition.Sh.SquareMatch.Assembly.Rates

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Build

open Shells Exchange Graphical
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

/-- The auxiliary constants and the exceptional set of IV.2. -/
structure Design where
  E : Match.Bounds
  Φ : Finset (ℝ × ℝ × ℝ)
  G : Set Copies
  D₀ : ℝ
  ξ : ℝ
  ξ' : ℝ
  τ : ℝ

/-- R4 after choosing the two tolerances and a common window. -/
def MeetingsAt (B : Swap.Setting) (F : Design) : Prop :=
  ∃ C c n₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ n₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n → Refill.Regime B.S B.ρ B.ζ d →
      ∃ E, Refill.Retain B.S B.ρ B.b₀ P N d C c E ∧
        ∀ ω ∈ E, ∀ o ∈ bulk d.n d.T B.ρ, d.contributes (N ω) o →
          Refill.Most B.ρ d.n (1/50) fun j =>
            Refill.Tests B.S d (N ω) o (radius j) F.D₀ F.ξ F.ξ' B.w

def AllTests (B : Swap.Setting) (F : Design) (v n : ℝ) : Prop :=
  ∀ j, n ^ (1-B.ρ/2) ≤ radius j → radius j ≤ n ^ (1-B.ρ/4) →
    ∀ z ∈ F.G, z ∈ Variables.good B.U B.σ B.Z B.D j →
    ∀ L : List ℕ, (∀ l ∈ L, l ≤ j) → ∀ i,
      Tested F.E F.Φ B.S v (radius j) B.h (n ^ (6 : ℝ)) (side i (assign B.S.B B.D L z))

structure Chosen (B : Swap.Setting) (F : Design) (M : Swap.Space) (v : ℝ) : Prop where
  tau : 0 < F.τ
  ae : ∀ᵐ x ∂M.fresh, values x ∈ F.G
  tests : ∀ᶠ n : ℝ in atTop, AllTests B F v n
  meets : MeetingsAt.{u} B F
  original : Originals F.E F.Φ B.S v B.D B.w B.h F.τ
  change : Changed F.E F.Φ M B.S v F.D₀ B.D F.ξ F.ξ' B.w B.h F.τ

/-- A smaller slack only removes eligible pairs. -/
lemma restrict_tests {S : Scales} {d : Data} {m : Counts} {o : Cut}
    {r D ξ ξ' a b w : ℝ} (hB : 0 ≤ S.B r) (ha : a ≤ ξ) (hb : b ≤ ξ')
    (ht : Refill.Tests S d m o r D ξ ξ' w) : Refill.Tests S d m o r D a b w := by
  intro J
  have mono {x y : ℝ} {p : History} (h : x ≤ y)
      (h1 : d.nearWinner m (Refill.listOf d J) (x * S.B r) p) :
      d.nearWinner m (Refill.listOf d J) (y * S.B r) p := by
    obtain ⟨hp,l,hp',h₁,h₂⟩ := h1
    exact ⟨hp,l,hp',h₁,h₂.trans (mul_le_mul_of_nonneg_right h hB)⟩
  exact ⟨fun p q hp hq => (ht J).1 p q ⟨mono ha hp.1,hp.2⟩ ⟨mono ha hq.1,hq.2⟩,
    fun p q hp hq => (ht J).2 p q ⟨mono hb hp.1,hp.2⟩ ⟨mono hb hq.1,hq.2⟩⟩

end TetrominoDeposition.Sh.SquareMatch.Build
