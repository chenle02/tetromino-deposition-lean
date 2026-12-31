/-
Le Chen. T:sh-order, I14c. W3 of L:sh-i14, the working windows and the three arrays, and
the matching input of J2 for the bar. Book, Chapter 20. The input is the bar's form of
Swap.Setting.MatchingInput. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightReconstructTarget
public import TetrominoDeposition.Sh.UprightExchangeTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.Matching

open Graphical (Counts)
open Shells
open Cell (AxisZ Copies Tag)
open Exchange (Clock Cut Pairs System)
open Exchange.Match (Bounds)
open Shells.Variables (Scales)
open Upright.Cuts (MassBound eta)

universe u

/-! ### W3 at one radius -/

/-- The windows of the common definitions, at any real radius. -/
def pair (S : Scales) (r D h w : ℝ) : Windows.Pair :=
  let sites := {i : ℤ | |(i : ℝ)| ≤ w * S.W r}
  ⟨before (-(h*r)), after (h*r), sites, sites, {q | |(q.2 : ℝ)| < D/2 * S.W r}⟩

/-- The windows of an original work under tests 1 and 2 alone, so at every
radius with passing shells. R4 is not used. -/
def OldWindows (q : Parameters) (S : Scales) (v r : ℝ) : Prop :=
  ∀ (L R : ℝ) (X : AxisZ) (d : Cuts.Data) (m : Counts) (o : Cut),
    Passes q.E q.Φ S v r q.h R X → Sees X (Refill.system d m o) →
    Ready S r L q.τ R d m o →
      let V := pair S r q.D q.h q.w
      Windows.Fits V (Refill.system d m o) ∧ Windows.Catches V (Refill.system d m o) L

/-- L:sh-w3 at one radius. In every assignment (k,l) with an admitted filling
the windows work, the three arrays are those of the original l, and the
ordinary maximum gains the saving up to one unit b(r). -/
def Matches (q : Parameters) (S : Scales) (v r : ℝ) (σ : Fin 4 → ℝ) : Prop :=
  ∀ (O : Originals) (L R : ℝ) (Z Y f : Copies) (pts : Bool → Set (ℝ × Tag)),
    O.Pass q S v r L R Z → O.Changed q S v r R σ pts Z Y f →
  ∀ (k l : Bool) (t : System), O.Assigned q S r Y f k l t →
    let V := pair S r q.D q.h q.w
    Windows.Fits V t ∧ Windows.Catches V t L ∧ Arrays V (O.system l) t ∧
      ∀ J, |Windows.best t J - Windows.best (O.system k) J - (∑ i, σ i) * S.B r| ≤ S.B r

/-- W3. The separation δ of the lines is fixed by W1 after ξ. The width w
follows both and precedes ξ', as in R4. -/
def Equality (S : Scales) (v : ℝ) : Prop :=
  ∀ (E : Bounds) (Dc : ℝ), 2 ≤ Dc →
  ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ D₀ : ℝ, A₀ ≤ D₀ →
  ∃ A₁ : ℝ, Dc+3 < A₁ ∧ D₀ ≤ A₁ ∧ ∀ D : ℝ, A₁ ≤ D →
  ∃ A₂ : ℝ, Dc+1 < A₂ ∧ ∀ Hc : ℝ, A₂ ≤ Hc →
  ∀ ξ : ℝ, ξ ∈ Ioc 0 1 → ∀ δ : ℝ, δ ∈ Ioo 0 1 → ∃ w : ℝ, w ∈ Ioo 0 (1/4) ∧
  ∀ ξ' : ℝ, ξ' ∈ Ioc 0 ξ →
  ∃ (Φ : Finset (ℝ × ℝ × ℝ)) (ε h₀ e₀ : ℝ),
    (∀ φ ∈ Φ, 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2) ∧
    0 < ε ∧ h₀ ∈ Ioo 0 (1/16) ∧ e₀ ∈ Ioo 0 (δ/20) ∧
  ∀ h : ℝ, h ∈ Ioc 0 h₀ → ∀ e : ℝ, e ∈ Ioc 0 e₀ →
  ∃ τ r₀ : ℝ, 0 < τ ∧ S.t₀ ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
    let q : Parameters := ⟨E,Φ,Dc,D₀,D,Hc,ξ,ξ',w,δ,ε,h,e,τ⟩
    OldWindows q S v r ∧
      ∀ σ : Fin 4 → ℝ, (∀ i, 10*Hc ≤ σ i) → Matches q S v r σ

/-! ### The matching input of J2 -/

section Trial

variable (t : Swap.Trial) {A : Type} [MeasurableSpace A]

/-- R1, R4 and W1–W3 as J2 uses them, for one size and pair of lists. The
original windows work at every radius with passing shells. The radii in bad
fail a meeting test of R4 in one of the copies. At the others one event H
serves almost every filling which passes the shells before the change. -/
def MatchAt (κ : Measure A) (c : Swap.Changes A) (extra : ℕ → Set (Clock × Clock))
    (p err : ℝ) : Prop :=
  ∃ V : Set Pairs, MeasurableSet V ∧ mass t Vᶜ ≤ ENNReal.ofReal err ∧
    ∀ x ∈ V,
      (∀ j ∈ t.indices, x ∈ t.shells j → ∀ k, Works t j (original t x k)) ∧
      ∃ bad ⊆ t.indices, 25 * bad.card ≤ t.indices.card ∧
        ∀ j ∈ t.indices, j ∉ bad → x ∈ t.shells j → t.lenses x ∈ extra j →
          ∃ H : Set A, MeasurableSet H ∧ ENNReal.ofReal p ≤ κ H ∧ ∀ a ∈ H,
            let y := t.change c j x a
            diagonal t j x y ∧
            ∀ᵐ f ∂t.M.fresh, (patch t j).fill x f ∈ t.shells j →
              let u := (patch t j).fill y f
              ∀ k l, Works t j (assigned t j u k l) ∧
                Arrays (windows t.B j) (original t x l) (assigned t j u k l)

end Trial

/-- The input of J2. The geometry is fixed before η. The changes and the
additional tests at a size precede the lists, the offers and the cuts. -/
def MatchingInput (B : Swap.Setting) (M : Swap.Space) : Prop :=
  ∀ η : ℝ, η ∈ Ioo 0 1 →
    ∃ p C K d : ℝ, p ∈ Ioc 0 1 ∧ 0 < C ∧ 0 < K ∧ 0 < d ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ (A : Type) (_ : MeasurableSpace A) (κ : Measure A) (_ : IsProbabilityMeasure κ)
          (c : Swap.Changes A) (extra : ℕ → Set (Clock × Clock)),
          Swap.ChangesAt B M n κ c C ∧
          (∀ j ∈ Swap.levels n B.ρ, Swap.Setting.Extra M j η (extra j)) ∧
          ∀ l : Bool → Ordered.Offers, let t : Swap.Trial := ⟨B,M,n,l⟩
          t.Allowed → MatchAt t κ c extra p (K * (n : ℝ)^(-d))

/-- One geometry for the shells of IV.2 and for the matching. -/
def Supplied (S : Scales) (b₀ ρ ζ a : ℝ) (M : Swap.Space) : Prop :=
  ∃ B : Swap.Setting, B.S = S ∧ B.b₀ = b₀ ∧ B.ρ = ρ ∧ B.ζ = ζ ∧ B.a = a ∧
    B.Geometry ∧ B.ShellInput M ∧ MatchingInput B M

end TetrominoDeposition.Sh.Upright.Matching

namespace TetrominoDeposition.Sh

open Shells.Variables (Scales)
open Upright.Cuts (MassBound eta)
open Upright.Matching

/-- I14c. The first part is deterministic. The second takes W1, W3, IV.2, B4,
R1 and R4 to the input of J2, for every clock space with the exchange laws. -/
structure UprightMatched.{u} : Prop where
  arrays : UprightPaths.{u} → Upright.PriceUnits →
    ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g → 0 ≤ g 0 →
      Reconstruction S (g 0) → Equality S (g 0)
  input : UprightPaths.{u} → Upright.PriceUnits →
    ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g → 0 ≤ g 0 →
      EightChanges.{u} S (g 0) → LineData S (g 0) → Equality S (g 0) →
      Upright.Swaps.Estimates.{u} S (g 0) →
    ∀ P₅ : ℝ, 0 < P₅ → MassBound.{u} S 4 (1/4) P₅ → ∀ b₀ : ℝ, P₅ < b₀ →
    ∀ ρ ζ a : ℝ, ρ ∈ Ioo 0 (1/2) → ζ ∈ Ioc 0 ρ →
      a ∈ Ioc 0 (eta S * min (ρ/16) (ζ/8)) →
      Upright.Refill.Positive.{u} S ρ ζ b₀ → Upright.Refill.Meetings.{u} S ρ ζ b₀ →
    ∀ M : Swap.Space, M.Law → Supplied S b₀ ρ ζ a M

end TetrominoDeposition.Sh
