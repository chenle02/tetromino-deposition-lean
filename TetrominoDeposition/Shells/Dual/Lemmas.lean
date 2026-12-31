/-
Le Chen. The deterministic dual: reusable estimates. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Scales

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Shells.Dual

open Variables (Scales kappa)

/-- Physical scales and an even convex velocity function. -/
structure Standing (S : Scales) (v : ℝ → ℝ) : Prop where
  physical : S.Physical v
  even : ∀ p, v (-p) = v p
  convex : ConvexOn ℝ univ v

/-- The values whose supremum defines φ(q). -/
def values (v : ℝ → ℝ) (q : ℝ) : Set ℝ := range fun p => p * q - kappa v p

/-- φ(q). Every clause below that uses it also states `BddAbove`. -/
def phi (v : ℝ → ℝ) (q : ℝ) : ℝ := sSup (values v q)

/-- E:tt-dual with both ratios, the attainment and the slopes. -/
def Comparison (S : Scales) (v : ℝ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r in atTop,
    BddAbove (values v (S.u r)) ∧
    c * S.B r / r ≤ phi v (S.u r) ∧ phi v (S.u r) ≤ C * S.B r / r ∧
    c / S.B r ≤ phi v (S.u r) / S.u r ∧ phi v (S.u r) / S.u r ≤ C / S.B r ∧
    (∃ p, p * S.u r - kappa v p = phi v (S.u r)) ∧
    ∀ p, p * S.u r - kappa v p = phi v (S.u r) → 0 < p ∧ p ≤ C / S.B r

/-- The first inequality of E:tt-dual-power. -/
def Tripling (v : ℝ → ℝ) : Prop :=
  ∃ q₀ C : ℝ, 0 < q₀ ∧ 0 < C ∧ ∀ q, 0 < q → q ≤ q₀ →
    BddAbove (values v q) ∧ BddAbove (values v (3 * q)) ∧
    phi v (3 * q) ≤ C * phi v q

/-- The second inequality of E:tt-dual-power, with a = S.a. -/
def Power (S : Scales) (v : ℝ → ℝ) : Prop :=
  ∃ q₀ C : ℝ, 0 < q₀ ∧ 0 < C ∧ ∀ q, 0 < q → q ≤ q₀ → ∀ l, 0 < l → l ≤ 1 →
    BddAbove (values v q) ∧ BddAbove (values v (l * q)) ∧
    phi v (l * q) ≤ C * l ^ (1 + S.a) * phi v q

/-- E:tt-K: K_r(p) = r κ(p/b(r))/b(r) is bounded on |p| ≤ P₀. -/
def BoundedK (S : Scales) (v : ℝ → ℝ) : Prop :=
  ∀ P₀ : ℝ, ∃ M : ℝ, ∀ᶠ r in atTop, ∀ p, |p| ≤ P₀ →
    r * kappa v (p / S.B r) / S.B r ≤ M

/-- The four reusable estimates, with the target. -/
def DualLemmas : Prop :=
  ∀ (S : Scales) (v : ℝ → ℝ), Standing S v →
    Comparison S v ∧ Tripling v ∧ Power S v ∧ BoundedK S v

end TetrominoDeposition.Shells.Dual
