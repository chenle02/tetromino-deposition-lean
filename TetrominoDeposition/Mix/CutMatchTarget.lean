/-
Le Chen. Statement only: eight changes and the exact matching of two
windows, L:mix-match with L:mix-a73 and L:mix-a74. The constants are common to all fractions 0
< α ≤ 1. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Exchange.MatchTarget
public import TetrominoDeposition.Mix.StripLinesTarget
public import TetrominoDeposition.Mix.CutRadiiTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Cell (AxisZ Copies Horizon Tag exchangeAt fillAt)
open Exchange
open Exchange.Match (Bounds Agrees SameStrips)
open Shells
open Shells.Variables (side)

/-! ### One radius

This is `Exchange.Match.Matching` at one radius, with the units of space and of cost apart. -/

/-- The units at one radius: r is a physical duration, w the unit of space, b the unit of cost, in
launches. For a fraction α they are r/α, A_r² and A_r/d, and w is b² only at α = 1. -/
structure Units where
  r : ℝ
  w : ℝ
  b : ℝ

/-- The units of the diagram X at the sticky radius r with the scale A. -/
def cutUnits {S : Type*} [MeasurableSpace S] (X : Diagram S) (r A : ℝ) : Units :=
  ⟨r / X.α, A ^ 2, A / X.d⟩

/-- The clocks at times |t| ≤ h r and sites |i| ≤ D w: the hole at h = 1, the part that is filled
at small h. -/
def cutHole (U : Units) (D h : ℝ) : Horizon :=
  fun p => if |(p.1 : ℝ)| ≤ D * U.w then (h * U.r).toNNReal else 0

/-- Assignment (k, l): the exterior of the hole from the copy k, its interior from l. -/
def cutAssigned (U : Units) (D : ℝ) (Z : Copies) (k l : Bool) : AxisZ :=
  if k = l then side k Z else side k (exchangeAt (cutHole U D 1) Z)

/-- Test 1 for one clock field: the path estimates at a good radius under every option, at finitely
many triples (K, A, η), for the time radius 8 and the gap 1/16. The offered paths last at most N,
and the offers are within R. -/
def CutTested (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (U : Units) (v h N R : ℝ) (Y : AxisZ) : Prop :=
  ∀ o : ZeroOption, ∀ φ ∈ Φ,
    let L := E.C * (1 + φ.1 + φ.2.1) ^ E.k
    let δ := E.δ φ.1 φ.2.1 φ.2.2
    Variables.BoundedPaths Y o v U.r U.w U.b 8 φ.1 φ.2.1 L δ φ.2.2 ∧
    Variables.Connections Y o v U.r U.w U.b 8 φ.1 (1/16) L δ φ.2.2 ∧
    OfferedPaths Y o v U.r U.w U.b 8 φ.1 L δ φ.2.2 N R ∧
    Variables.Returns Y o v U.r U.w U.b φ.1 h φ.2.2

/-- All four assignments are regular, have no launch at the times -hr and hr of the windows, and
pass test 1. -/
def CutAdmitted (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (U : Units) (v D h N R : ℝ) (Z : Copies) :
    Prop :=
  ∀ k l, RegularAxis (cutAssigned U D Z k l) ∧
    (∀ z : Tag, ¬ Launch (cutAssigned U D Z k l) (-(h * U.r)) z ∧
      ¬ Launch (cutAssigned U D Z k l) (h * U.r) z) ∧
    CutTested E Φ U v h N R (cutAssigned U D Z k l)

/-- Tests 2 and 3 for one original system, with all slacks at most τ b: the two witnesses, the six
options, and the meetings with the separation win at the cut. -/
structure CutOriginal (U : Units) (D₀ ξ ξ' win τ N R : ℝ) (s : System) : Prop where
  good : s.Admissible
  room : 8 * U.r ≤ s.cut.1 ∧ 8 * U.r ≤ s.rest ∧ s.hor ≤ N
  sites : (∀ k, |(s.list.site k : ℝ) - s.cut.2| ≤ R) ∧ |(s.list.j : ℝ) - s.cut.2| ≤ R
  paths : PathsAt s.counts s.bits s.hor s.list s.cut (τ * U.b)
  options : ∀ o ∈ sixOptions, ∀ (J : Bool) (p : History) (c : ℝ), s.Runs o J p c →
    c + p.reward ≤ s.best J + τ * U.b
  meets : s.MeetsMany U.r U.w U.b D₀ ξ ξ' win

/-- The windows |x| ≤ win w at the relative times -hr and hr, and |x| < D w / 2 between them. -/
def cutWindows (U : Units) (D h win : ℝ) : WindowPair where
  u := h * U.r
  w := h * U.r
  first := siteWindow 0 (win * U.w)
  second := siteWindow 0 (win * U.w)
  region := {q | |(q.2 : ℝ)| < D/2 * U.w}

/-- A change that only adds finitely many launches, inside the four strips and at |x| < (D-1) w.
They are found from the clocks of the strips and the randomness a. The clauses hold at every point:
where an addition is impossible, none is made. -/
structure CutAdds (U : Units) (D : ℝ) {V : Type} [MeasurableSpace V]
    (pts : Clock × Clock → V → Bool → Set (ℝ × Tag)) (c : Clock × Clock → V → Clock × Clock) :
    Prop where
  meas : Measurable (uncurry c)
  reads : ∀ X Y, SameStrips U.r X Y → ∀ a, pts X a = pts Y a
  inside : ∀ X a k, (pts X a k).Finite ∧ ∀ q ∈ pts X a k,
    U.r/2 < |q.1| ∧ |q.1| < 2 * U.r ∧ |(q.2.1 : ℝ)| < (D-1) * U.w
  adds : ∀ X a k t z, Launch (side k (c X a)).1 t z ↔
    Launch (side k X).1 t z ∨ (t, z) ∈ pts X a k

/-- The eight changes at one radius, in coordinates about the two cuts, for the ordinary clock law
μ. The change c, its law ρ, the saving σ and the test G come before the cuts, the lists and the
offers. For almost every input X in G whose two systems pass the tests there is a set H of the
randomness, of probability at least q, that serves all admitted fillings f and all assignments. A
changed system t has the horizon, list and cut of the original k and the changed clocks of the
assignment (k, l). Its arrays agree with those of the original l, and its best values are those of k
raised by σ b, up to one unit b. All clocks are regular records, points of the type `Clock`. -/
def CutMatch (μ : Measure AxisZ) (v : ℝ) (U : Units) (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ))
    (D₀ D ξ win ξ' h τ η q M : ℝ) : Prop :=
  ∃ σ : ℝ,
  ∃ (V : Type) (_ : MeasurableSpace V) (ρ : Measure V) (_ : IsProbabilityMeasure ρ)
    (pts : Clock × Clock → V → Bool → Set (ℝ × Tag))
    (c : Clock × Clock → V → Clock × Clock), CutAdds U D pts c ∧
  ∀ (θ : Measure Clock) [IsProbabilityMeasure θ], θ.map Subtype.val = μ →
    ((θ.prod θ).prod ρ).map (uncurry c) ≤ ENNReal.ofReal M • θ.prod θ ∧
    ∃ G : Set (Clock × Clock), MeasurableSet G ∧ 1 - η ≤ (θ.prod θ).real G ∧
      (∀ X Y, SameStrips U.r X Y → (X ∈ G ↔ Y ∈ G)) ∧
      ∀ᵐ X ∂θ.prod θ, X ∈ G → ∀ (L N R : ℝ) (s : Bool → System), 0 < L → 5 * L ≤ τ * U.b →
        (∀ k, (s k).axis = (side k X).1 ∧ CutOriginal U D₀ ξ ξ' win τ N R (s k)) →
        CutAdmitted E Φ U v D h N R (values X) →
        ∃ H : Set V, MeasurableSet H ∧ ENNReal.ofReal q ≤ ρ H ∧ ∀ a ∈ H, ∀ f : Copies,
          CutAdmitted E Φ U v D h N R (fillAt (cutHole U D h) (values X) f) →
          ∀ (k l : Bool) (t : System), t.Admissible →
            t.hor = (s k).hor → t.list = (s k).list → t.cut = (s k).cut →
            t.axis = cutAssigned U D (fillAt (cutHole U D h) (values (c X a)) f) k l →
            Agrees (cutWindows U D h win) L (s l) t ∧
              ∀ J, |t.best J - (s k).best J - σ * U.b| ≤ U.b

/-! ### All fractions -/

/-- **L:mix-match, L:mix-a73 and L:mix-a74.** E holds the constants of the path estimates at a good
radius. After it come D₀ and every large D; the slack ξ, then the window win; the slack ξ', then the
triples Φ of test 1 and every small h; the size τ of the small slacks; the probability η of the
input test, then the chance q, the density bound M and the first radius r₀. All of them come before
the fraction, the clocks, the radius and the scale. The saving σ may depend on them. -/
def UniformCutMatch.{v} : Prop :=
  ∀ E : Bounds, ∃ D₀ D₁ : ℝ, 1 ≤ D₀ ∧ D₀ ≤ D₁ ∧ ∀ D, D₁ ≤ D →
  ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ win : ℝ, 0 < win ∧ win < 1/4 ∧
  ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ ξ → ∃ (Φ : Finset (ℝ × ℝ × ℝ)) (h₀ : ℝ),
    (∀ φ ∈ Φ, 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2) ∧ 0 < h₀ ∧ h₀ < 1/16 ∧
  ∀ h : ℝ, 0 < h → h ≤ h₀ → ∃ τ : ℝ, 0 < τ ∧
  ∀ η : ℝ, 0 < η → η < 1 → ∃ q M r₀ : ℝ, 0 < q ∧ 0 < M ∧ 1 ≤ r₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A : ℝ), r₀ ≤ r → IsScale X r A →
      CutMatch (filmLaw X) (rawSpeed X) (cutUnits X r A) E Φ D₀ D ξ win ξ' h τ η q M

/-- The matching from the scale and the prescribed lines (L:mix-a71, D7). The path estimates (C9),
the witnesses, the options and the meetings (D9) are tests on the input, so they are not inputs of
the unit. The scale gives A_r a lower bound that is common to all fractions. -/
def CutMatchSupply.{v} : Prop := UniformScale.{v} → UniformLines.{v} → UniformCutMatch.{v}

end TetrominoDeposition.Mix
