/-
Le Chen. The two parts of the realization that are proved apart, with
fixed statements. The first is on the list of radii: the clauses `Locality` and `Shells`. The
second is on the cuts: the discarded sets, the original systems and the visits to the windows.
Book, Chapter 19. After `Exchange/Radii/ListTarget` and `ChoiceTarget`.
-/
module

public import TetrominoDeposition.Mix.RadiiSupplyTarget
public import TetrominoDeposition.Mix.Realize.Tests
public import TetrominoDeposition.Exchange.Radii.ListTarget
public import TetrominoDeposition.Exchange.Radii.ChoiceTarget

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Mix.Realize

open Ages (Diagram)
open Exchange
open Exchange.Radii hiding radius
open Exchange.Match (Bounds)
open Shells
open Shells.Variables (Band side span radius sampled)
open Cell (AxisZ RecordZ Copies Horizon Tag)

/-- The bound for one shell, as `UniformShellTests` gives it. -/
def SeldomFails {S : Type*} [MeasurableSpace S] (X : Diagram S)
    (U : Band → ℕ → RecordZ × RecordZ → ℝ) (F κ Z : ℝ) : Prop :=
  ∀ (I : Band) (i : ℕ), (copiesLaw X).real {z | ∃ j, radius i * span I ≤ radius j ∧
    z ∉ shellTest X U κ Z I j} ≤ F * Real.exp (-(Z * radius i ^ κ))

/-! ### The list of radii -/

/-- The path tests at one level under every exchange up to that level. The offered paths last at
most n^6/α, with offers within n^6. -/
def PathTests {S : Type*} [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ) (t₀ D : ℝ) (E : Bounds)
    (Φ : Finset (ℝ × ℝ × ℝ)) (h : ℝ) (n j : ℕ) (z : Copies) : Prop :=
  ∀ J : List ℕ, (∀ l ∈ J, l ≤ j) → ∀ k : Bool,
    CutTested E Φ (cutUnits X (radius j) (A (radius j))) (rawSpeed X) h
      ((n : ℝ) ^ (6 : ℝ) / X.α) ((n : ℝ) ^ (6 : ℝ)) (side k (ageAssign X A t₀ D J z))

/-- The patch at the i-th radius of the list, for the horizon H and the slack L in launches. The
inner shell tests and the set K are the shell event, the outer shell tests the outer event, the
strips of the larger radii the guard. The options event is the set V at every radius. -/
def agePatch (X : Diagram Clock) {C : ℝ → ℤ → AxisZ → AxisZ} (hC : Translates C) (H : ℝ)
    (l : Bool → Ordered.Offers) (good : Set Clock) (G : Set Pairs) (swap : Horizon → Pairs → Pairs)
    (fill : Horizon → Pairs → Clock × Clock → Pairs) (wt : Ordered.Weights Pairs) (A : ℝ → ℝ)
    (D h w L : ℝ) (U : Band → ℕ → RecordZ × RecordZ → ℝ) (κ Z : ℝ) (E : Bounds)
    (Φ : Finset (ℝ × ℝ × ℝ)) (ρ : ℝ) (n b : ℕ) {R : Type}
    (c : Fin (Ordered.dyadicCount n ρ) → Clock × Clock → R → Clock × Clock) (K V : Set Pairs)
    (ready : Fin (Ordered.dyadicCount n ρ) → Set Pairs) (i : Fin (Ordered.dyadicCount n ρ)) :
    Ordered.Patch Pairs (Clock × Clock) R (Option Signature) :=
  patch hC H X.N X.B l good G X.law swap fill wt (ageScales X A) (ageRadius X (level ρ n i))
    D h w L (c i)
    (view C H ⁻¹' ageInside X U κ Z h (level ρ n i) ∩ K)
    (view C H ⁻¹' ageOutside X U κ Z h (level ρ n i))
    (view C H ⁻¹' ageStrips X U κ Z (level ρ n i) (sooner ρ n b i)) (ready i)
    {x | CutAdmitted E Φ (cutUnits X (radius (level ρ n i)) (A (radius (level ρ n i))))
      (rawSpeed X) D h ((n : ℝ) ^ (6 : ℝ) / X.α) ((n : ℝ) ^ (6 : ℝ)) (view C H x)} V

/-- **Part 1.** The clauses `Locality` and `Shells` over the list. The distance b depends on the
constants of the shell tests, on h = 2^(-e), on the constants M, q of the change and on ε. It comes
before the fraction, the variables U, the cylinder factor D and the size n. The set K is chosen
inside any set of full measure. The horizon H, the offers, the weights, the cut law τ and the change
c are free. "Almost every" in the path tests is for four independent samples of the clocks. -/
def AgeListSupply : Prop :=
  ∀ (F κ Z : ℝ), 0 < κ → 1 ≤ Z → ∀ (e : ℕ) (M q ε : ℝ), 2 ≤ e → 0 < M → 0 < q → 0 < ε →
  ∃ b : ℕ, 0 < b ∧ ∀ X : Diagram Clock, Reads X.α X.law X.N X.B →
  ∀ (C : ℝ → ℤ → AxisZ → AxisZ) (hC : Translates C),
    Measurable (fun x : ℝ × ℤ × AxisZ => C x.1 x.2.1 x.2.2) →
  ∀ (A : ℝ → ℝ) (t₀ D : ℝ) (U : Band → ℕ → RecordZ × RecordZ → ℝ), ScaleFrom X t₀ A → 1 ≤ D →
    ShellReaders X A t₀ D F U → SeldomFails X U F κ Z →
  ∀ (ρ : ℝ) (n : ℕ), 1 ≤ n → (∀ i : Fin (Ordered.dyadicCount n ρ), e + 1 ≤ level ρ n i) →
    (∀ i : Fin (Ordered.dyadicCount n ρ), t₀ ≤ radius (level ρ n i)) →
  ∀ (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ)), let h : ℝ := 1 / 2^e
    (∀ᵐ x ∂(X.law.prod X.law).prod (X.law.prod X.law),
      let z := sampled (Cell.stored X.N X.B) x
      ∀ i : Fin (Ordered.dyadicCount n ρ), z ∈ shellsGood X U κ Z (level ρ n i) →
        PathTests X A t₀ D E Φ h n (level ρ n i) z) →
  ∀ (H : ℝ) (l : Bool → Ordered.Offers) (good : Set Clock) (G : Set Pairs)
    (swap : Horizon → Pairs → Pairs) (fill : Horizon → Pairs → Clock × Clock → Pairs)
    (τ : Measure Cut) [IsProbabilityMeasure τ],
    Fine X.N X.B H good → Operations C H G swap fill →
      OperationLaws C H G swap fill X.law τ →
  ∀ (wt : Ordered.Weights Pairs) (w L : ℝ) (R : Type) [MeasurableSpace R] (θ : Measure R)
    [IsProbabilityMeasure θ]
    (pts : Fin (Ordered.dyadicCount n ρ) → Clock × Clock → R → Bool → Set (ℝ × Tag))
    (c : Fin (Ordered.dyadicCount n ρ) → Clock × Clock → R → Clock × Clock),
    (∀ i, CutAdds (cutUnits X (radius (level ρ n i)) (A (radius (level ρ n i)))) D
      (pts i) (c i)) →
    (∀ i, ((X.law.prod X.law).prod θ).map (uncurry (c i)) ≤
      ENNReal.ofReal M • X.law.prod X.law) →
  ∀ η : ℝ, (copiesLaw X).real (shellsMissed X U κ Z (1-ρ/2) (1-ρ/4) (1/100) n) ≤ η →
  ∀ K₀ : Set Pairs, (∀ᵐ z ∂Ordered.jointLaw τ X.law, z ∈ K₀) →
  ∃ K ⊆ K₀ ∩ G, MeasurableSet K ∧ (∀ᵐ z ∂Ordered.jointLaw τ X.law, z ∈ K) ∧
    ∀ (ready : Fin (Ordered.dyadicCount n ρ) → Set Pairs)
      (T : Ordered.Tests Pairs (Ordered.dyadicCount n ρ)), MeasurableSet T.V →
      let p := agePatch X hC H l good G swap fill wt A D h w L U κ Z E Φ ρ n b c K T.V ready
      (∀ i, T.shell i = (p i).Eᶜ) → (∀ i, T.guard i = ((p i).d.guardTest θ q)ᶜ) →
        Ordered.Locality (τ.prod τ) (X.law.prod X.law) (X.law.prod X.law) θ wt T p b q ∧
          Ordered.Shells (τ.prod τ) (X.law.prod X.law) T p b (M+1) q ε η

/-! ### The cuts -/

/-- The set V: in both copies a cut of the bulk with weight, outside the discarded set. -/
def keptPairs (X : Diagram Clock) (ζ ρ : ℝ) (good : Set Clock)
    (bad : Ordered.Offers → Set (Cut × Clock)) (n : ℕ) (l : Bool → Ordered.Offers) : Set Pairs :=
  {z | ∀ k, cutAt z k ∈ exchangeBulk X ζ ρ n ∧ (cutAt z k, clockAt z k) ∉ bad (l k) ∧
    0 < ((stickyFamily X (stickyHor X ζ) good).sample n (l k)).weight (cutAt z k) (clockAt z k)}

/-- The meetings of L:mix-many fail at the radius 2^j in the original k. A system that is not
admissible is no failure, since the count is asked at every point of V. -/
def unmetAt (X : Diagram Clock) (C : ℝ → ℤ → AxisZ → AxisZ) (H : ℝ) (l : Bool → Ordered.Offers)
    (A : ℝ → ℝ) (D₀ ξ ξ' w : ℝ) (k : Bool) (j : ℕ) : Set Pairs :=
  let u := cutUnits X (radius j) (A (radius j))
  {z | (systemAt C H X.N X.B l z k).Admissible ∧
    ¬ (systemAt C H X.N X.B l z k).MeetsMany u.r u.w u.b D₀ ξ ξ' w}

/-- What the options and the meetings of D9 give at the size n for two allowed lists: the clauses
`support` and `Meetings`, the regularity of V, and at a point of V with admissible originals the
tests of D10 and the visit to the windows. The slack L = log^4(2+n)/d is in launches. -/
structure AgeChoice (X : Diagram Clock) (C : ℝ → ℤ → AxisZ → AxisZ) (ζ ρ : ℝ) (good : Set Clock)
    (A : ℝ → ℝ) (D₀ ξ ξ' w D h τ Λ δ : ℝ) (bad : Ordered.Offers → Set (Cut × Clock)) (n : ℕ)
    (l : Bool → Ordered.Offers) : Prop where
  regular : MeasurableSet (keptPairs X ζ ρ good bad n l)
  support : ∀ z, (Ordered.rearrange z).1 ∉ bad (l false) → (Ordered.rearrange z).2 ∉ bad (l true) →
    0 < Ordered.mass (Ordered.paired (stickyExperiment X ζ good (bad (l false)) n (l false))
      (stickyExperiment X ζ good (bad (l true)) n (l true))) z → z ∈ keptPairs X ζ ρ good bad n l
  meetings : ∀ x ∈ keptPairs X ζ ρ good bad n l, ∀ k,
    50 * Ordered.failures (fun i : Fin (Ordered.dyadicCount n ρ) =>
      unmetAt X C (stickyHor X ζ n) l A D₀ ξ ξ' w k (level ρ n i)) x ≤ Ordered.dyadicCount n ρ
  slack : ∀ i : Fin (Ordered.dyadicCount n ρ),
    5 * cutSlack X n ≤ τ * (A (radius (level ρ n i)) / X.d)
  original : ∀ x ∈ keptPairs X ζ ρ good bad n l, ∀ (i : Fin (Ordered.dyadicCount n ρ)) (k : Bool),
    let s := systemAt C (stickyHor X ζ n) X.N X.B l x k
    let j := level ρ n i
    s.Admissible → x ∉ unmetAt X C (stickyHor X ζ n) l A D₀ ξ ξ' w k j →
      CutOriginal (cutUnits X (radius j) (A (radius j))) D₀ ξ ξ' w τ
        ((n : ℝ) ^ (6 : ℝ) / X.α) ((n : ℝ) ^ (6 : ℝ)) s
  visit : ∀ x ∈ keptPairs X ζ ρ good bad n l, ∀ (i : Fin (Ordered.dyadicCount n ρ)) (k : Bool),
    let s := systemAt C (stickyHor X ζ n) X.N X.B l x k
    let u := cutUnits X (radius (level ρ n i)) (A (radius (level ρ n i)))
    s.Admissible →
      (∀ o ∈ sixOptions, OfferedPaths s.axis o (rawSpeed X) u.r u.w u.b 8 1 Λ δ (w/2)
        ((n : ℝ) ^ (6 : ℝ) / X.α) ((n : ℝ) ^ (6 : ℝ))) →
      (h * u.r ≤ s.cut.1 ∧ h * u.r ≤ s.rest) ∧ (cutWindows u D h w).Catches s (cutSlack X n)

/-- **Part 2.** The discarded sets are small and serve every two allowed lists. The slack ξ comes
before the window w, and ξ', the constants K, c of the discarded sets after it. Then come the
constants of the visit, and last the first size n₀. All of them come before the fraction, the
clocks, the good set and the scale. -/
def AgeChoiceSupply : Prop :=
  UniformScale.{0} → UniformOptions.{0} → UniformCutMeetings.{0} →
  ∀ a b R t₀ : ℝ, PowerRatioWith.{0} a b R t₀ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1/2 ∧
  ∀ ρ ζ : ℝ, 0 < ζ → ζ ≤ ρ → ρ ≤ ρ₀ → ∀ D₀ : ℝ, 1 ≤ D₀ → ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧
  ∀ w : ℝ, 0 < w → ∃ ξ' K c : ℝ, 0 < ξ' ∧ ξ' ≤ ξ ∧ 0 < K ∧ 0 < c ∧
  ∀ D h τ Λ δ : ℝ, 0 < δ → 0 < h → h ≤ δ → h ≤ 1/16 → 0 < τ → 0 < Λ → 2*Λ < D →
  ∃ n₀ : ℕ, ∀ X : Diagram Clock, Reads X.α X.law X.N X.B →
    ∀ good : Set Clock, GoodSetP X.law X.N X.B (stickyHor X ζ) good →
    ∀ A : ℝ → ℝ, ScaleFrom X t₀ A → ∀ C : ℝ → ℤ → AxisZ → AxisZ, Translates C →
    ∀ n : ℕ, n₀ ≤ n → ∃ bad : Ordered.Offers → Set (Cut × Clock),
      (∀ l : Ordered.Offers, l.allowed n (A n ^ 2) (exchangeGap a b ζ ρ) →
        SmallBad X ζ ρ K c n (bad l)) ∧
      ∀ l : Bool → Ordered.Offers, (∀ k, (l k).allowed n (A n ^ 2) (exchangeGap a b ζ ρ)) →
        AgeChoice X C ζ ρ good A D₀ ξ ξ' w D h τ Λ δ bad n l

end TetrominoDeposition.Mix.Realize
