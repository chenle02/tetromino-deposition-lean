/-
Le Chen. B2–B4, inputs and assembly for L:sh-b2, L:sh-b3 and L:sh-b4. Book, Chapter 20.
Statements only. The conclusion is in Sh/CutMassTarget.lean.
-/
module

public import TetrominoDeposition.Sh.CutMassTarget
public import TetrominoDeposition.Sh.VacancyTruncationTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor
open Shells.Variables (Scales radius)

universe u

/-- The common scope. All sizes and durations are real. -/
def ForModel (F : (ℝ → ℝ) → Scales → ℝ → ℝ → Prop) : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Speed.{u} g → S.Physical g →
    ∀ C₀ c₀ : ℝ, 2 ≤ C₀ → 0 < c₀ → F g S C₀ c₀

/-- A finite set and a measurable membership test at arbitrary fixed slack, before making the
logarithmic choice. -/
def PairReader : Prop :=
  ∀ (d : Data) (h : ℝ),
    let pairs := fun m => {ix : ℤ × ℤ | ∃ t ∈ Ico (ix.1 : ℝ) ((ix.1 : ℝ)+1),
      d.encounter m h t ix.2}
    ∃ E : Set ((ℤ × ℤ) × Counts), MeasurableSet E ∧
      ∀ m, good m → (pairs m).Finite ∧ ∀ ix, (ix,m) ∈ E ↔ ix ∈ pairs m

/-- The two ordinary arrival tables, on every layer. -/
def Reached (d : Data) (m : Counts) (C₅ : ℝ) : Prop :=
  ∀ c : Layer, Span (pre d.T) c → Span c (post 0) →
    let D := Vacancy.rows m d.T d.A d.right c
    ∀ i, D.A i ≠ ⊥ ∨ D.B i ≠ ⊥ → |(i : ℝ)| ≤ C₅ * d.T

/-- The same reach threshold works for every failure power. -/
def Reach : Prop := ForModel.{u} fun _ S C₀ c₀ =>
  ∃ K : ℝ, 1 ≤ K ∧ ∀ C₅ : ℝ, K ≤ C₅ → ∀ J : ℝ, 0 < J →
    Uniform.{u} S C₀ c₀ fun C Ω _ P N d =>
      ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ C * d.n ^ (-J) ∧
        ∀ ω ∈ E, good (N ω) ∧ Reached d (N ω) C₅

/-- Polynomial bounds on the whole space, before discarding clocks. The total weight costs at most
order T⁴. -/
def Crude : Prop := ForModel.{u} fun _ S C₀ c₀ =>
  ∀ p : ℝ, 1 ≤ p → Uniform.{u} S C₀ c₀ fun C _ _ P N d =>
    (∀ D : ℝ, 1 ≤ D → Bound P (fun ω => d.count D (N ω)) p (C * (d.T : ℝ)^2)) ∧
    Bound P (fun ω => d.mass (N ω) univ) p (C * (d.T : ℝ)^4)

def slack (d : Data) (D : ℝ) : ℝ := Real.log (2 + (d.T : ℝ)) ^ D

/-- At backward age t both faces are evaluated in the original slab. -/
def atLayer (d : Data) (t : ℝ) (e : Bool) : Layer :=
  layer (d.T - t.toNNReal,e)

/-- A1 applied up to one unit past the early cutoff. The displacement bound is for each individual
path. -/
def EarlyMotion : Prop := ForModel.{u} fun _ S C₀ c₀ =>
  ∀ D ε J : ℝ, 1 ≤ D → 0 < ε → 0 < J →
    Uniform.{u} S C₀ c₀ fun C Ω _ P N d => d.a ≤ eta S * ε / 2 →
      ∃ b : ℝ, 0 ≤ b ∧ 2*b + slack d D < c₀ * d.n ^ (-d.a) * S.W d.n ∧
        ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ C * d.n ^ (-J) ∧
          ∀ ω ∈ E, ∀ A ∈ ({d.A,d.right} : Set Sources), ∀ p,
            d.nearWinner (N ω) A (slack d D) p →
            ∀ t ∈ Ioo 0 (d.T : ℝ), t ≤ d.n ^ (1-ε) + 1 → ∀ e : Bool,
              |((p.site (atLayer d t e) : ℝ) - p.start)| ≤ b

/-- Include both endpoints of the dyadic range. -/
def levels (n d₁ d₂ : ℝ) : Finset ℕ :=
  Finset.Ico ⌈d₁ * Real.log n / Real.log 2⌉₊ (⌊d₂ * Real.log n / Real.log 2⌋₊ + 1)

abbrev Index := ℤ × ℤ

def band (d : Data) (C₅ : ℝ) : Finset Index :=
  Finset.Icc ⌈Real.sqrt d.n - 1⌉ (⌈(d.T : ℝ)⌉ - 1) ×ˢ
    Finset.Icc (-⌊C₅ * (d.T : ℝ)⌋) ⌊C₅ * (d.T : ℝ)⌋

def centre (S : Scales) (r : ℝ) (ix : Index) : ℝ × ℤ :=
  let l := ⌈S.W r⌉
  (r * ⌊(ix.1 : ℝ) / r⌋ - 20*r, l * ⌊(ix.2 : ℝ) / l⌋)

/-- A4(3). The cost is velocity times duration minus pay. -/
def Connect (m : Counts) (v R H : ℝ) (y : ℤ) (a b : Layer) (i k : ℤ) : Prop :=
  ∃ p, path m a b p ∧ p.start = i ∧ p.finish = k ∧
    v * (time b - time a) - pay p ≤ H ∧
    ∀ c, p.On none c → |(p.site c : ℝ) - y| ≤ R

/-- One path in A4(1–3). Rζ is the rectangle of part (A3). The score uses the two deterministic
pre-layers at u ± 2r. -/
def AtCentre (S : Scales) (d : Data) (m : Counts) (v K r u₀ : ℝ) (y : ℤ)
    (A : Sources) (p : History) : Prop :=
  let l := atLayer d (u₀-2*r) false
  let h := atLayer d (u₀+2*r) false
  let R := K * S.W r
  let H := K * S.B r
  d.nearWinner m A H p ∧
  (∀ t ∈ Icc (u₀-8*r) (u₀+8*r), ∀ e, |(p.site (atLayer d t e) : ℝ) - y| ≤ R) ∧
  pay (p.restrict l h) - v * (4*r) ≤ H ∧
  ∀ t ∈ Icc u₀ (u₀+r), ∀ e, ∀ i : ℤ, |(i : ℝ) - y| ≤ 4*S.W r →
    Connect m v R H y l (atLayer d t e) (p.site l) i ∧
    Connect m v R H y (atLayer d t e) h i (p.site h)

/-- Eζ(K) for the two deterministic lists with free ends. -/
def CentreEvent (S : Scales) (d : Data) (m : Counts) (v K : ℝ) (j : ℕ) (ix : Index) : Prop :=
  let r := radius j
  let z := centre S r ix
  let c := atLayer d (z.1-2*r) false
  0 ≤ z.1 - 8*r ∧ z.1 + 8*r ≤ d.T ∧
  ∃ p q, AtCentre S d m v K r z.1 z.2 d.A p ∧ AtCentre S d m v K r z.1 z.2 d.right q ∧
    (p.restrict (pre d.T) c).Apart (q.restrict (pre d.T) c) none

/-- At most a quarter of the radii fail. -/
def Frequent (I : Finset ℕ) (f : ℕ → Prop) : Prop :=
  4 * (I.filter fun j => ¬ f j).card ≤ I.card

/-- IV.2 on the original assignment. Choose the confinement constant before requesting the A4
tests. -/
def ShellCover : Prop := ForModel.{u} fun g S C₀ c₀ =>
  ∀ C₅ D d₁ d₂ J : ℝ, 1 ≤ C₅ → 1 ≤ D → 0 < d₁ → d₁ < d₂ → d₂ < 1/2 → 0 < J →
    ∃ K : ℝ, 10 ≤ K ∧ Uniform.{u} S C₀ c₀ fun C Ω _ P N d =>
      let I := levels d.n d₁ d₂
      I.Nonempty ∧ ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ C * d.n ^ (-J) ∧
        ∀ ω ∈ E, ∀ ix ∈ band d C₅, ix ∈ d.pairs D (N ω) →
          Frequent I fun j => CentreEvent S d (N ω) (g 0) K j ix

/-- A4 with the tests on disjoint strips, specialized to the grid. The per-radius bound includes
the multiplicity of integer pairs mapping to the same centre and test. No independence from
the shell event is asserted. -/
def TestedCounts : Prop := ForModel.{u} fun g S C₀ c₀ =>
  ∀ C₅ d₁ d₂ K p J : ℝ, 1 ≤ C₅ → 0 < d₁ → d₁ < d₂ → d₂ < 1/2 →
    10 ≤ K → 1 ≤ p → 0 < J → Uniform.{u} S C₀ c₀ fun C Ω _ P N d =>
      let I := levels d.n d₁ d₂
      ∃ G : ℕ → (ℝ × ℤ) → Set Ω, (∀ j z, MeasurableSet (G j z)) ∧
        (∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ C * d.n ^ (-J) ∧
          ∀ ω ∈ E, ∀ ix ∈ band d C₅, Frequent I fun j => ω ∈ G j (centre S (radius j) ix)) ∧
        ∀ j ∈ I, Bound P
          (fun ω => (((band d C₅).filter fun ix =>
            CentreEvent S d (N ω) (g 0) K j ix ∧ ω ∈ G j (centre S (radius j) ix)).card : ℝ))
          p (C * d.n ^ (2*d₂))

/-- A1 on short blocks, connections and depth. This is simultaneous in the layer and in both
spatial arguments. -/
def Gradients : Prop := ForModel.{u} fun _ S C₀ c₀ =>
  ∀ C₅ : ℝ, 1 ≤ C₅ → ∃ P₅ : ℝ, 0 < P₅ ∧
    ∀ J : ℝ, 0 < J → Uniform.{u} S C₀ c₀ fun C Ω _ P N d =>
      ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ C * d.n ^ (-J) ∧
        ∀ ω ∈ E, good (N ω) ∧ ∀ c, Span (pre d.T) c → Span c (post 0) →
          let H := fun i => (continuation (N ω) c (post 0) i).unbotD 0
          ∀ i k : ℤ, |(i : ℝ)| ≤ C₅ * d.T + 5 → |i-k| ≤ 3 →
            |H i - H k| ≤ Real.log (2 + d.n) ^ P₅

/-- V.4 specialized at κ₀ = ζ/(2+2ζ). The same site at age 0.45T works for both classes. Rerouting
preserves the start and the later suffix, with no loss in the prefix. -/
def Route (d : Data) (m : Counts) (h : ℝ) : Prop :=
  let c := atLayer d (9*(d.T : ℝ)/20) false
  ∃ z : ℤ, ∀ A ∈ ({d.A,d.right} : Set Sources),
    (∀ p, extreme m A (pre d.T) (post 0) true p → p.site c = z) ∧
    ∀ p, d.nearWinner m A h p →
      ∃ q, path m (pre d.T) (post 0) q ∧ q.start = p.start ∧ q.site c = z ∧
        ∀ t ∈ Ico ((d.T : ℝ)/2) (d.T : ℝ), ∀ e, let a := atLayer d t e
          q.site a = p.site a ∧ pay (p.restrict (pre d.T) a) ≤ pay (q.restrict (pre d.T) a) ∧
          q.restrict a (post 0) = p.restrict a (post 0)

/-- The allowance and probability powers precede the offers and a.
The probability power also precedes all moment orders. -/
def CommonRouting : Prop := ForModel.{u} fun _ S C₀ c₀ =>
  ∀ ζ : ℝ, ζ ∈ Ioo 0 (1/2) → ∃ ε₄ γ : ℝ, 0 < ε₄ ∧ 0 < γ ∧
    Uniform.{u} S C₀ c₀ fun C Ω _ P N d => d.LateRegime S ζ →
      ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ C * d.n ^ (-γ) ∧
        ∀ ω ∈ E, good (N ω) ∧ Route d (N ω) ((d.T : ℝ) ^ ε₄)

/-- X3, B1, and X4b's cap reader use their existing types. The remaining inputs are above. -/
def FromInputs : Prop :=
  AnchorRightSite.{u} → AnchorVacancyBounds → Vacancy.CapReaders →
  PairReader → Reach.{u} → Crude.{u} → EarlyMotion.{u} →
  ShellCover.{u} → TestedCounts.{u} → Gradients.{u} → CommonRouting.{u} →
  AnchorCutMass.{u}

end TetrominoDeposition.Sh.Cuts.Parts
