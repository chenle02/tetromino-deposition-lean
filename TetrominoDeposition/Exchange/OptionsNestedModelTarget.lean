/-
Le Chen. The join J3 of M4, M5 and M9. The tests of the count and of the failure,
averaged over the clocks of their boxes, are nested tests in the sense of M9. Book, Chapter
16. Lemmas of the proof of P:tt-many, not statements.
-/
module

public import TetrominoDeposition.Exchange.OptionsFill
public import TetrominoDeposition.Exchange.OptionsNestedTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)

/-- The conditional expectation given the clocks outside the box, by new clocks in it. -/
def average (μ : Measure AxisZ) (lo hi : ℝ) (F : Set ℤ) (f : AxisZ → ℝ≥0∞) (X : AxisZ) : ℝ≥0∞ :=
  ∫⁻ Y, f (fillBox lo hi F X Y) ∂μ

/-- New clocks in the box do not change g, almost surely. This is `OffBox` up to null sets and
up to launches on the faces of the box. -/
def Blind (μ : Measure AxisZ) (lo hi : ℝ) (F : Set ℤ) (g : AxisZ → ℝ≥0∞) : Prop :=
  ∀ᵐ w ∂μ.prod μ, g (fillBox lo hi F w.1 w.2) = g w.1

/-- The four rules for averages. The last one gives the form that M5 asks for: a strictly
smaller closed box, since the filling replaces a half-open interval of times. -/
def AverageSupply.{u} : Prop :=
  ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Graphical.Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    ∀ (lo hi : ℝ) (F : Set ℤ), lo ≤ hi →
      (∀ f, Measurable f → Measurable (average μ lo hi F f) ∧ Blind μ lo hi F (average μ lo hi F f)) ∧
      (∀ f g, Measurable f → Measurable g → Blind μ lo hi F g →
        ∫⁻ X, g X * f X ∂μ = ∫⁻ X, g X * average μ lo hi F f X ∂μ) ∧
      (∀ g, Measurable g → Blind μ lo hi F g → average μ lo hi F g =ᵐ[μ] g) ∧
      ∀ (lo' hi' : ℝ) (F' : Set ℤ), lo ≤ lo' → lo' ≤ hi' → hi' ≤ hi → F' ⊆ F →
        (∀ g, Measurable g → Blind μ lo hi F g → Blind μ lo' hi' F' g) ∧
        (lo < lo' → hi' < hi → ∀ f, Measurable f → OffBox lo' hi' F' (average μ lo hi F f))

/-- A box for each scale and centre. -/
structure Boxes (A : Type) where
  lo : ℕ → A → ℝ
  hi : ℕ → A → ℝ
  sites : ℕ → A → Set ℤ

namespace Boxes

variable {A : Type} (b : Boxes A)

def In (j' : ℕ) (a' : A) (j : ℕ) (a : A) : Prop :=
  b.lo j a ≤ b.lo j' a' ∧ b.hi j' a' ≤ b.hi j a ∧ b.sites j' a' ⊆ b.sites j a

def Out (μ : Measure AxisZ) (j : ℕ) (a : A) (g : AxisZ → ℝ≥0∞) : Prop :=
  Blind μ (b.lo j a) (b.hi j a) (b.sites j a) g

/-- The set where the event E has conditional probability at least 1/2 given the clocks
outside the box. -/
def half (μ : Measure AxisZ) (j : ℕ) (a : A) (E : Set AxisZ) : Set AxisZ :=
  {X | 2⁻¹ ≤ average μ (b.lo j a) (b.hi j a) (b.sites j a) (E.indicator 1) X}

/-- The book's D_a, from the event I of the count. -/
def first (μ : Measure AxisZ) (I : ℕ → A → Set AxisZ) (j : ℕ) (a : A) : AxisZ → ℝ≥0∞ :=
  (b.half μ j a (I j a)).indicator 1

open scoped Classical in
/-- The book's D_{aa'}, from I at the small box and the failure T at the large one. -/
def child (μ : Measure AxisZ) (I T : ℕ → A → Set AxisZ) (j : ℕ) (a : A) (j' : ℕ) (a' : A) :
    AxisZ → ℝ≥0∞ :=
  if b.In j' a' j a then (b.half μ j' a' (I j' a' ∩ T j a)).indicator 1 else 0

end Boxes

open scoped Classical in
/-- The hypotheses are the first moment of the count, the failure bound of M4 and the second
moment of M5, the last two against weights which do not see the large box. The conclusion is the
hypothesis of `NestedCount`. -/
def NestedModelSupply.{u} : Prop :=
  ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Graphical.Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    ∀ (A : Type) (b : Boxes A) (D : Finset ℕ) (d : ℕ) (centres : ℕ → Finset A)
      (I T : ℕ → A → Set AxisZ) (c τ K q : ℝ),
      (∀ j a, b.lo j a ≤ b.hi j a) → (∀ j a, MeasurableSet (I j a)) →
      (∀ j a, MeasurableSet (T j a)) → 0 ≤ c → 0 ≤ τ → 0 ≤ K → 0 < q → 4*(τ*K) ≤ q^2 →
      (∀ j ∈ D, ∑ a ∈ centres j, μ (I j a) ≤ ENNReal.ofReal (c/2)) →
      (∀ j ∈ D, ∀ a ∈ centres j, ∀ g, Measurable g → b.Out μ j a g →
        ∫⁻ X, g X * (T j a).indicator 1 X ∂μ ≤ ENNReal.ofReal τ * ∫⁻ X, g X ∂μ) →
      (∀ j ∈ D, ∀ j' ∈ D, j' + d ≤ j → ∀ a ∈ centres j, ∀ g, Measurable g → b.Out μ j a g →
        ∫⁻ X, g X * (∑ a' ∈ (centres j').filter fun a' => b.In j' a' j a,
          (I j' a').indicator 1 X) ^ 2 ∂μ ≤ ENNReal.ofReal K * ∫⁻ X, g X ∂μ) →
      Nested μ D d c q centres (b.first μ I) (b.child μ I T) (b.Out μ)

end TetrominoDeposition.Exchange
