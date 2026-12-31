/-
Le Chen. Interior contenders with arbitrary pair prices in a cylinder. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Own

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

open Diameter (slab Region)
open Variables (Scales)

variable {m : ℕ}

def Confined (a t y W : ℝ) (X : AxisZ) (p : History) : Prop :=
  slab a t X p ∧ p.Confined none (siteWindow y W)

/-- Maximize in the outer cylinder. Apply the inner restriction
after comparing each full priced reward to that maximum. -/
def Retained (a t y W w b : ℝ) (ends : Fin m → ℤ × ℤ) (r : Fin m → ℝ)
    (X : AxisZ) (p : History) : Prop :=
  Contender (Confined a t y W X) (Pairs ends r) b p ∧ p.Confined none (siteWindow y w)

def MeetIn (a t h : ℝ) (p q : History) : Prop :=
  ∀ x z : ℝ, a ≤ x → z ≤ a+t → h ≤ z-x → ∃ c, time c ∈ Ioo x z ∧ p.MeetsAt q none c

def Fail (a t y W w b h l : ℝ) (ends : Fin m → ℤ × ℤ) (r : Fin m → ℝ)
    (X : AxisZ) : Prop :=
  ∃ p q, Retained a t y W w b ends r X p ∧ Retained a t y W w b ends r X q ∧
    ¬ (p.Close q none h ∧ MeetIn a t l p q)

/-- One measurable event, local for every price vector on regular
records. Independent prices have any probability law. The integer
arrays and their sizes range over countable sets. -/
def Priced (μ : Measure AxisZ) (a t y W w b h l ξ : ℝ)
    (ends : Fin m → ℤ × ℤ) : Prop :=
  ∃ A : Set ((Fin m → ℝ) × AxisZ), MeasurableSet A ∧
    (∀ X, RegularAxis X → ∀ r, (r,X) ∈ A ↔ Fail a t y W w b h l ends r X) ∧
    (∀ r, (Region.mk a (a+t) (siteWindow y W)).Local (fun X => (r,X) ∈ A)) ∧
    (∀ r, μ.real {X | (r,X) ∈ A} ≤ ξ) ∧
    ∀ ν : Measure (Fin m → ℝ), IsProbabilityMeasure ν → (ν.prod μ).real A ≤ ξ

def Inside (μ : Measure AxisZ) (S : Scales) : Prop :=
  ∀ D d β ξ w : ℝ, 0 < d → d < D → β ∈ Ioo (0:ℝ) 1 → 0 < ξ → 0 < w →
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ t : ℝ in Filter.atTop, ∀ a : ℝ, ∀ y : ℤ,
      ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ,
        Priced μ a t y (D*S.W t) ((D-d)*S.W t) (σ*S.B t) (w*S.W t) (β*t) ξ ends

end TetrominoDeposition.Shells.Interior
