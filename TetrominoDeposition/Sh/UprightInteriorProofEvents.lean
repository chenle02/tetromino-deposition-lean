/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Single-law goals
and their exact comparisons with the cylinder events. Adapted from Shells, Interior.Own,
Interior.Midpoints, Interior.Proximity, Interior.Cylinder.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofPrices

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

def Own (a t y w d : ℝ) (X : AxisZ) (p : History) : Prop :=
  p.start ∈ siteWindow y w ∧ p.finish ∈ siteWindow y w ∧
    Contender (slab a t X) (Pairs (m := 1) (fun _ => (p.start,p.finish)) (fun _ => 0)) d p

def Mid (a t y w d : ℝ) (X : AxisZ) : Set ℤ :=
  {i | ∃ p, Own a t y w d X p ∧ p.site (middle a t) = i}

def Cover (μ : Measure AxisZ) (S : Scales) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ h : ℝ, 0 < h →
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ᶠ t : ℝ in Filter.atTop, ∀ b ∈ Ioc (0:ℝ) b₀,
    ∀ a : ℝ, ∀ y : ℤ, ∃ E, Reads (fun X =>
      ¬ Covered M (h*S.W t) (Mid a t y (K*S.W t) (b*S.B t) X)) E ∧ μ.real E ≤ δ

/-- Arbitrarily small chance of a close pair in two independent systems.
Both endpoint sets are centred at the same deterministic site. -/
def Separation (μ : Measure AxisZ) (S : Scales) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ δ : ℝ, 0 < δ → ∃ h b : ℝ, 0 < h ∧ 0 < b ∧
    ∀ᶠ t : ℝ in Filter.atTop, ∀ a : ℝ, ∀ y : ℤ, ∃ E,
      ReadsPair (fun X => let Y := Mid a t y (K*S.W t) (b*S.B t)
        Near (h*S.W t) (Y X.1) (Y X.2)) E ∧ (μ.prod μ).real E ≤ δ

abbrev ClosePair := Sh.Upright.Cylinder.ClosePair

def CloseLimit (μ : Measure AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ δ : ℝ, 0 < δ → ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ h ∈ Ioc (0:ℝ) h₀, ∀ᶠ t : ℝ in Filter.atTop,
      ∀ a : ℝ, ∀ y : ℤ, ∃ E,
        Reads (ClosePair v a t y (K*S.W t) (K*S.B t) (h*S.W t)) E ∧ μ.real E ≤ δ

variable {m : ℕ}

def Retained (a t y W w b : ℝ) (ends : Fin m → ℤ × ℤ) (r : Fin m → ℝ)
    (X : AxisZ) (p : History) : Prop :=
  Contender (Confined a t y W X) (Pairs ends r) b p ∧ p.Confined none (siteWindow y w)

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

lemma own_iff {a t y w b : ℝ} {X : AxisZ} {p : History} :
    Own a t y w b X p ↔ Sh.Upright.Cylinder.Own a t y w b X p := by
  simp only [Own, Sh.Upright.Cylinder.Own, Sh.Upright.Priced.Near,
    Sh.Upright.Priced.Scores, contender_iff]

lemma mid_eq_target (a t y w b : ℝ) : Mid a t y w b = Sh.Upright.Cylinder.Mid a t y w b := by
  funext X
  simp only [Mid, Sh.Upright.Cylinder.Mid, own_iff]

lemma fail_eq_target (a t y W w b h l : ℝ) (e : Fin m → ℤ × ℤ) :
    Fail a t y W w b h l e = Sh.Upright.Cylinder.Fail a t y W w b h l e := by
  funext r X
  simp only [Fail, Sh.Upright.Cylinder.Fail, Retained, Sh.Upright.Cylinder.Retained,
    Sh.Upright.Cylinder.Scores, contender_iff, and_assoc]

end TetrominoDeposition.Shells.Interior.BarIn
