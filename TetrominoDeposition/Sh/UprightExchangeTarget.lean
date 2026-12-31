/-
Le Chen. T:sh-order, I14f. J3 of L:sh-i14 and the full integrals. Book, Chapter 20. The
J2 output is the bar's form of Swap.Setting.Creation. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightFirstTarget
public import TetrominoDeposition.Sh.UprightFlatMixedTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Classical

namespace TetrominoDeposition.Sh.Upright.Matching

open Exchange (Clock Pairs)
open Shells.Variables (Scales)
open Upright.Cuts (eta)

/-! ### The output of J2 -/

section Trial

variable (t : Swap.Trial) {A : Type} [MeasurableSpace A]

/-- The integral of Λ = (X₁+Y₁)(X₂+Y₂) over both bulk cuts and the clocks. -/
def mass (E : Set Pairs) : ℝ≥0∞ :=
  ∫⁻ x in E, ENNReal.ofReal (Ordered.mass (weights t) x) ∂t.law

/-- The change keeps the three arrays of each copy, up to constants. -/
def diagonal (j : ℕ) (x y : Pairs) : Prop :=
  ∀ k, Arrays (windows t.B j) (original t x k) (original t y k)

/-- T_r of E:sh-exchange-3 with K_r inside. -/
def attempt (κ : Measure A) (c : Swap.Changes A) (p : ℝ) (b j : ℕ) : Set Pairs :=
  t.shells j ∩ t.guard b j ∩ {x | ENNReal.ofReal (p/2) ≤ κ {a |
    let y := t.change c j x a
    y ∈ Ordered.safe t.M.fresh (patch t j) ∧ y ∈ t.guard b j ∧ diagonal t j x y}}

def preserves (κ : Measure A) (c : Swap.Changes A) (p : ℝ) (b j : ℕ) (x y : Pairs) : Prop :=
  y ∈ success t j ∧ Ordered.mass (weights t) y = Ordered.mass (weights t) x ∧
  ∀ i ∈ t.indices, j + b ≤ i →
    (y ∈ success t i ↔ x ∈ success t i) ∧
    (y ∈ attempt t κ c p b i ↔ x ∈ attempt t κ c p b i)

/-- J2 at one size and pair of lists. Membership of the output in U is
not required. -/
def Creates (κ : Measure A) (c : Swap.Changes A) (p : ℝ) (b : ℕ) (err : ℝ) : Prop :=
  (∀ j ∈ t.indices, MeasurableSet (attempt t κ c p b j)) ∧
  ∃ U : Set Pairs, MeasurableSet U ∧ mass t Uᶜ ≤ ENNReal.ofReal err ∧
    ∀ x ∈ U,
      9 * t.indices.card ≤ 10 * (t.indices.filter fun j => x ∈ attempt t κ c p b j).card ∧
      ∀ j ∈ t.indices, x ∈ attempt t κ c p b j →
        ∃ H : Set A, MeasurableSet H ∧ ENNReal.ofReal (p/2) ≤ κ H ∧
          ∀ a ∈ H, preserves t κ c p b j x (t.change c j x a)

end Trial

/-- J2 for the bar. One choice of constants, and one change at each
radius for all cuts, lists and offers of a given size. -/
def Creation (B : Swap.Setting) (M : Swap.Space) : Prop :=
  ∃ (p C K c₀ : ℝ) (b : ℕ), p ∈ Ioc 0 1 ∧ 0 < C ∧ 0 < K ∧ 0 < c₀ ∧
    0 < b ∧ 2 / (2:ℝ)^b ≤ B.h ∧
    ∀ᶠ n : ℕ in atTop,
      ∃ (A : Type) (_ : MeasurableSpace A) (κ : Measure A) (_ : IsProbabilityMeasure κ)
        (c : Swap.Changes A), Swap.ChangesAt B M n κ c C ∧
        ∀ l : Bool → Ordered.Offers, let t : Swap.Trial := ⟨B,M,n,l⟩
        t.Allowed →
          (∀ o ∈ t.region ×ˢ t.region, ∀ j ∈ t.indices,
            ((M.fixed o).prod κ).map (Function.uncurry (t.change c j)) ≤
              ENNReal.ofReal C • M.fixed o) ∧
          Creates t κ c p b (K * (n : ℝ)^(-c₀))

/-! ### The estimate -/

/-- The strict range of the radii in Section S:sh-radii, for the bar. -/
def Range (S : Scales) (c₁ ρ ζ a : ℝ) : Prop :=
  ρ ∈ Ioo 0 (min (1/2) (2*c₁/3)) ∧ ζ ∈ Ioc 0 ρ ∧
    a ∈ Ioc 0 (eta S * min (ρ/16) (ζ/8))

/-- J1 and J2 on one clock space and geometry, for the parameters given.
No determinant occurs here. -/
def Exchanges (S : Scales) (b₀ ρ ζ a : ℝ) : Prop :=
  ∃ (M : Swap.Space) (B : Swap.Setting), B.S = S ∧ B.b₀ = b₀ ∧ B.ρ = ρ ∧ B.ζ = ζ ∧ B.a = a ∧
    M.Law ∧ B.Geometry ∧ FirstSuccess B M ∧ Creation B M

end TetrominoDeposition.Sh.Upright.Matching

namespace TetrominoDeposition.Sh

open Shells.Variables (Scales)
open Upright.Cuts (MassBound eta)
open Upright.FlatSubtraction (Determinant)
open Upright.Matching (Range Exchanges)
open Upright.Refill (FreeDiameter CapBound Positive)

/-- E:sh-bar-exchange-I14 for the full integrals, on the whole range and
at the parameters which the book chooses. The power c₁ is the one of
IV.3(1). B4 bounds the total mass, R1 the mass outside the bulk and the
cap bound the mass which the truncation removes. J1 and J2 are the last
premise. -/
def UprightExchange.{u} : Prop :=
  Upright.PriceUnits → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
    ∀ P₅ : ℝ, MassBound.{u} S 4 (1/4) P₅ →
    ∀ c₁ : ℝ, 0 < c₁ → FreeDiameter.{u} S c₁ →
    ∀ b₀ : ℝ, 0 < P₅ → P₅ < b₀ → CapBound.{u} S b₀ →
      (∀ ρ ζ a : ℝ, Range S c₁ ρ ζ a → Positive.{u} S ρ ζ b₀ ∧ Exchanges S b₀ ρ ζ a) →
      (∀ ρ ζ a : ℝ, Range S c₁ ρ ζ a → Determinant.{u} S ζ a) ∧
      let ρ := min (1/4) (c₁/3)
      let a := eta S * ρ / 16
      Range S c₁ ρ ρ a ∧ Determinant.{u} S ρ a

end TetrominoDeposition.Sh
