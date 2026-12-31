/-
Le Chen. Six conditional interfaces for P:tt-exchange, Book, Chapter 16.
-/
module

public import TetrominoDeposition.Ordered.PolynomialTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω O X F A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace X]
  [MeasurableSpace F] [MeasurableSpace A] {τ : Measure O} {Q : Measure X}
  {ν : Measure F} {ρ : Measure A} {P : Measure Ω} {m b : ℕ} {ε η c M S D R C q : ℝ}

/-- A signature records the three arrays modulo their separate additive
constants, preserving missing entries. Agreement for matching requires
all entries finite. The indices are exterior first, then interior. -/
structure Patch (Ω F A Y : Type*) where
  r : Radius Ω F
  d : Attempt Ω A
  paths : Set Ω
  options : Set Ω
  works : Ω → Bool → Bool → Prop
  complete : Y → Prop
  signature : Ω → Bool → Bool → Y
  sameRegion : Ω → Ω → Bool → Prop

namespace Patch

variable (p : Patch Ω F A Y)

def aligned (x y : Ω) : Prop :=
  ∀ k i, p.works y k i ∧ p.complete (p.signature x i i) ∧ p.signature y k i = p.signature x i i

def E : Set Ω := p.r.shell ∩ p.d.outer

/-- Clock operations and the meanings of the four-assignment tests.
No equality of weights from array agreement is included here. -/
structure Operations (P : Measure Ω) (ν : Measure F) (ρ : Measure A) (w : Weights Ω) : Prop where
  swap : MeasurePreserving p.r.swap P P
  twice : Involutive p.r.swap
  fill : MeasurePreserving (uncurry p.r.fill) (P.prod ν) P
  overwrite : ∀ x a b, p.r.fill (p.r.fill x a) b = p.r.fill x b
  flip : MeasurePreserving p.r.flip ν ν
  commute : ∀ x a, p.r.fill (p.r.swap x) (p.r.flip a) = p.r.swap (p.r.fill x a)
  shell : MeasurableSet p.r.shell
  outer : MeasurableSet p.d.outer
  guard : MeasurableSet p.d.guard
  arrays : MeasurableSet p.d.arrays
  windows : ∀ i, MeasurableSet (p.r.windows i)
  output : Measurable p.d.output
  window_test : ∀ x i, x ∈ p.r.windows i ↔ (∀ k, p.works x k i) ∧
    p.complete (p.signature x false i) ∧ p.signature x false i = p.signature x true i
  array_test : ∀ x y, (x,y) ∈ p.d.arrays ↔ ∀ i,
    p.complete (p.signature x i i) ∧ p.signature x i i = p.signature y i i
  permute : ∀ x i, p.r.swap x ∈ p.r.windows i ↔ x ∈ p.r.windows (!i)
  original : ∀ᵐ x ∂P, ∀ i, p.r.value x i i = w x i
  assign : ∀ᵐ x ∂P, ∀ k i, p.r.value (p.r.swap x) k i = p.r.value x k (!i)
  outer_fill : ∀ x f, x ∈ p.d.outer → p.r.fill x f ∈ p.d.outer
  unchanged : ∀ᵐ z ∂P.prod ρ, ∀ i, p.sameRegion z.1 (p.d.output z) i
  strip : ∀ᵐ z ∂P.prod ρ, z.1 ∈ p.r.shell → p.d.output z ∈ p.r.shell
  fresh : ∀ x a, ∀ᵐ f ∂ν, p.r.fill (p.d.output (x,a)) f ∈ p.r.shell → p.r.fill x f ∈ p.r.shell
  outside : ∀ x y, (∀ f, p.r.fill x f = p.r.fill y f) →
    (x ∈ p.d.outer ↔ y ∈ p.d.outer) ∧ (x ∈ p.d.guard ↔ y ∈ p.d.guard) ∧
    ∀ a, (∀ f, p.r.fill (p.d.output (x,a)) f = p.r.fill (p.d.output (y,a)) f) ∧
      ((x,p.d.output (x,a)) ∈ p.d.arrays ↔ (y,p.d.output (y,a)) ∈ p.d.arrays)

/-- Two uses of L:tt-windows. All six options are part of works. -/
structure Windows (P : Measure Ω) (w : Weights Ω) : Prop where
  pair : ∀ᵐ x ∂P, ∀ i, p.works x false i → p.works x true i →
    p.signature x false i = p.signature x true i → p.r.value x false i = p.r.value x true i
  change : ∀ x y i, p.works x i i → p.works y i i → p.sameRegion x y i →
    p.signature x i i = p.signature y i i → w x i = w y i

end Patch

/-- Input from P:tt-time, including the truncation loss relative
to the untruncated first integral on the bulk. -/
structure TimeInput (e : Experiment Ω) (P : Measure Ω) (c M S R Xbulk : ℝ) : Prop where
  x_meas : Measurable e.x
  y_meas : Measurable e.y
  x_int : Integrable e.x P
  y_int : Integrable e.y P
  range : ∀ᵐ z ∂P, 0 ≤ e.x z ∧ 0 ≤ e.y z ∧ e.sum z ≤ M
  total : e.fullX + e.fullY ≤ S
  truncate : 0 ≤ Xbulk - e.bulkX P c ∧ Xbulk - e.bulkX P c ≤ R/2

/-- L:tt-options outside the bulk, using both time bounds. -/
def OutsideInput (e : Experiment Ω) (P : Measure Ω) (c R Xbulk : ℝ) :=
  Xbulk ≤ e.fullX ∧ e.bulkY P c ≤ e.fullY ∧
  e.fullX - Xbulk + (e.fullY - e.bulkY P c) ≤ R/2

/-- Mass of the discarded events of P:tt-many including L:tt-options. -/
def DiscardInput (e : Experiment Ω) (P : Measure Ω) (c D : ℝ) :=
  MeasurableSet e.bad ∧ c * (∫ z in e.bad, e.sum z ∂P) ≤ D

/-- Output law at a fixed pair o of cuts, embedded in the whole space. -/
def atCut (d : Attempt (O × X) A) (o : O) (z : X × A) := d.output ((o,z.1),z.2)

structure Shells (τ : Measure O) (Q : Measure X) (T : Tests (O × X) m)
    (p : Fin m → Patch (O × X) F A Y) (b : ℕ) (C q ε η : ℝ) : Prop where
  event : ∀ i, T.shell i = (p i).Eᶜ
  frequency : (τ.prod Q).real (excess T.shell) ≤ η
  paths : ∀ i x, x ∈ (p i).E → x ∈ (p i).paths
  invariant : ∀ i x, (p i).r.swap x ∈ (p i).r.shell ↔ x ∈ (p i).r.shell
  nested : ∀ i j : Fin m, i.val + b ≤ j.val → Nested (p i).r (p j).r
  rare : ∀ᵐ o ∂τ, ∀ i, (1 + ENNReal.ofReal (C/q)) *
    Q (Prod.mk o ⁻¹' (p i).d.guardᶜ) ≤ ENNReal.ofReal (ε^200)

/-- The two ordinary witnesses are common to all radii in the book.
Only their consequences for the options and original windows enter. -/
structure Options (T : Tests Ω m) (p : Fin m → Patch Ω F A Y) : Prop where
  eligible : ∀ x ∈ T.V, ∀ i, x ∈ (p i).options
  visit : ∀ x ∈ T.V, ∀ i, x ∈ (p i).E → ∀ k, (p i).works x k k

structure Meetings (T : Tests Ω m) : Prop where
  left : ∀ x ∈ T.V, 50 * failures T.left x ≤ m
  right : ∀ x ∈ T.V, 50 * failures T.right x ≤ m

/-- P:tt-match at the chosen tolerances, for all admitted fillings. -/
structure Matching (τ : Measure O) (Q : Measure X) (ν : Measure F) (ρ : Measure A)
    (T : Tests (O × X) m) (p : Fin m → Patch (O × X) F A Y) (C q ε : ℝ) : Prop where
  extra : CutTest τ Q ε T.extra
  ready : ∀ i x, x ∈ (p i).d.ready ↔ x ∉ T.extra i ∧ x ∉ T.left i ∧ x ∉ T.right i
  density : ∀ᵐ o ∂τ, ∀ i, (Q.prod ρ).map (atCut (p i).d o) ≤
    ENNReal.ofReal C • Q.map (Prod.mk o)
  success : ∀ i x, x ∈ (p i).paths → x ∈ (p i).options → x ∈ (p i).d.ready →
    ∃ H : Set A, MeasurableSet H ∧ ENNReal.ofReal (2*q) ≤ ρ H ∧ ∀ a ∈ H,
      let y := (p i).d.output (x,a)
      (p i).aligned x y ∧ ∀ᵐ f ∂ν, (p i).r.fill x f ∈ (p i).paths →
        (p i).aligned x ((p i).r.fill y f)

structure Locality (τ : Measure O) (Q : Measure X) (ν : Measure F) (ρ : Measure A)
    (w : Weights (O × X)) (T : Tests (O × X) m)
    (p : Fin m → Patch (O × X) F A Y) (b : ℕ) (q : ℝ) : Prop where
  regular : MeasurableSet T.V
  operations : ∀ i, (p i).Operations (τ.prod Q) ν ρ w
  guard : ∀ i, T.guard i = ((p i).d.guardTest ρ q)ᶜ
  parity : ∀ᵐ o ∂τ, ∀ h : Fin 2, iIndepSet
    (fun i : Fin m => if i.val % 2 = h.val then Prod.mk o ⁻¹' T.guard i else ∅) Q
  earlier : ∀ j, ∀ᵐ z ∂(τ.prod Q).prod ρ, z.1 ∈ (p j).d.guard →
    (p j).d.output z ∈ (p j).d.guard → ∀ i : Fin m, i.val + b ≤ j.val →
    let y := (p j).d.output z
    (∀ f, (p i).r.fill z.1 f = (p i).r.fill y f) ∧
    (z.1 ∈ (p i).r.shell ↔ y ∈ (p i).r.shell)

/-- Conditional reduction of P:tt-exchange to the six local and integral
inputs and the underlying clock operations. The scale estimates refer to
all sufficiently large instances when applied. -/
def ConditionalInterfaces.{u,v,s,t,y} : Prop :=
  ∀ L H : ℝ, 0 < L → 0 < H →
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
  ∀ (b : ℕ) (C q d : ℝ), 0 < b → 0 < C → 0 < q → 0 < d → d ≤ 1 →
  ∃ γ : ℝ, 0 < γ ∧
  ∀ (n : ℝ) (m : ℕ) (η c M S D R : ℝ),
    0 ≤ η → 0 ≤ c → 0 ≤ M → 0 ≤ S → 0 ≤ D →
    ScaleBounds n L H d γ m b η c M S D R →
    ∀ (O : Type u) (X : Type v) (F : Type s) (A : Type t) (Y : Type y)
      [MeasurableSpace O] [MeasurableSpace X] [MeasurableSpace F] [MeasurableSpace A]
      (τ : Measure O) (Q : Measure X) (ν : Measure F) (ρ : Measure A)
      [IsProbabilityMeasure τ] [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
      [IsProbabilityMeasure ρ] (l r : Experiment (O × X)) (u₁ u₂ : ℝ)
      (T : Tests (Joint O X) m) (p : Fin m → Patch (Joint O X) F A Y),
      let P := τ.prod Q
      TimeInput l P c M S R u₁ → TimeInput r P c M S R u₂ →
      OutsideInput l P c R u₁ → OutsideInput r P c R u₂ →
      DiscardInput l P c D → DiscardInput r P c D →
      (∀ z, (rearrange z).1 ∉ l.bad → (rearrange z).2 ∉ r.bad →
        0 < mass (paired l r) z → z ∈ T.V) →
      Locality (τ.prod τ) (Q.prod Q) ν ρ (paired l r) T p b q →
      Shells (τ.prod τ) (Q.prod Q) T p b C q ε η →
      (∀ i, (p i).Windows (jointLaw τ Q) (paired l r)) →
      Options T p → Meetings T → Matching (τ.prod τ) (Q.prod Q) ν ρ T p C q ε →
      |l.bulkX P c * r.bulkY P c - l.bulkY P c * r.bulkX P c| ≤ 18 * n ^ (-γ) ∧
      |l.fullX * r.fullY - l.fullY * r.fullX| ≤ 18 * n ^ (-γ)

end TetrominoDeposition.Ordered
