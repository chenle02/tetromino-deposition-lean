/-
Le Chen. T:sh-order, I10j. P:sh-bar-count V.3. Book, Chapters 16 and 20. Adapts
Shells.Interior.Own, Midpoints, Proximity and Cylinder to normalized bar scores. Statement
only.
-/
module

public import TetrominoDeposition.Sh.UprightBandsTarget
public import TetrominoDeposition.Sh.UprightDiameterTarget
public import TetrominoDeposition.Shells.Interior.Cylinder

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Upright.Cylinder

open Cell (AxisZ)
open Shells
open Shells.Variables (Scales)
open Shells.Diameter (Region slab)
open Bands (UnderClocks)

universe u

/-- Compare against the best unrestricted path for this very pair. -/
def Own (a t y w d : ℝ) (X : AxisZ) (p : History) : Prop :=
  p.start ∈ siteWindow y w ∧ p.finish ∈ siteWindow y w ∧
    Priced.Near X a t (Pairs (m := 1) (fun _ => (p.start,p.finish)) (fun _ => 0)) d p

def Mid (a t y w d : ℝ) (X : AxisZ) : Set ℤ :=
  {i | ∃ p, Own a t y w d X p ∧ p.site (Interior.middle a t) = i}

/-- Choose the number of intervals before their width. -/
def Cover (S : Scales) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ h : ℝ, 0 < h →
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ᶠ t : ℝ in atTop, ∀ b ∈ Ioc (0 : ℝ) b₀,
    ∀ a : ℝ, ∀ y : ℤ, UnderClocks.{u} fun μ => ∃ E, Reads (fun X =>
      ¬ Interior.Covered M (h*S.W t) (Mid a t y (K*S.W t) (b*S.B t) X)) E ∧ μ.real E ≤ δ

/-- A single pair of independent fields supplies the two sets of sites. -/
def Separation (S : Scales) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ δ : ℝ, 0 < δ → ∃ h b : ℝ, 0 < h ∧ 0 < b ∧
    ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, ∀ y : ℤ, UnderClocks.{u} fun μ => ∃ E,
      ReadsPair (fun X => let Y := Mid a t y (K*S.W t) (b*S.B t)
        Interior.Near (h*S.W t) (Y X.1) (Y X.2)) E ∧ (μ.prod μ).real E ≤ δ

/-- Only starts, costs and spacing are bounded. -/
def ClosePair (v a t y w d h : ℝ) (X : AxisZ) : Prop :=
  ∃ p q : History, slab a t X p ∧ p.start ∈ siteWindow y w ∧ cost v p ≤ d ∧
    slab a t X q ∧ q.start ∈ siteWindow y w ∧ cost v q ≤ d ∧
    p.Apart q none ∧ p.Close q none h

def CloseLimit (S : Scales) (v : ℝ) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ δ : ℝ, 0 < δ → ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ h ∈ Ioc (0 : ℝ) h₀, ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, ∀ y : ℤ,
      UnderClocks.{u} fun μ => ∃ E,
        Reads (ClosePair v a t y (K*S.W t) (K*S.B t) (h*S.W t)) E ∧ μ.real E ≤ δ

variable {m : ℕ}

def Scores (a t y W : ℝ) (ends : Fin m → ℤ × ℤ) (r : Fin m → ℝ) (X : AxisZ) : Set ℝ :=
  {s | ∃ p, Interior.Confined a t y W X p ∧ scored (Pairs ends r) p s}

/-- First maximize with the joint price in the outer cylinder.
Then retain only near optimizers confined to the smaller cylinder. -/
def Retained (a t y W w b : ℝ) (ends : Fin m → ℤ × ℤ) (r : Fin m → ℝ)
    (X : AxisZ) (p : History) : Prop :=
  Interior.Confined a t y W X p ∧
    (∃ s M, scored (Pairs ends r) p s ∧ IsGreatest (Scores a t y W ends r X) M ∧ M - s ≤ b) ∧
    p.Confined none (siteWindow y w)

def Fail (a t y W w b h l : ℝ) (ends : Fin m → ℤ × ℤ) (r : Fin m → ℝ)
    (X : AxisZ) : Prop :=
  ∃ p q, Retained a t y W w b ends r X p ∧ Retained a t y W w b ends r X q ∧
    ¬ (p.Close q none h ∧ Interior.MeetIn a t l p q)

/-- One measurable cylinder event for all price vectors. The price
coordinates can be dependent on each other and independent of the field. -/
def LocalBound (μ : Measure AxisZ) (a t y W w b h l ξ : ℝ)
    (ends : Fin m → ℤ × ℤ) : Prop :=
  ∃ A : Set ((Fin m → ℝ) × AxisZ), MeasurableSet A ∧
    (∀ X, RegularAxis X → ∀ r, (r,X) ∈ A ↔ Fail a t y W w b h l ends r X) ∧
    (∀ r, (Region.mk a (a+t) (siteWindow y W)).Local (fun X => (r,X) ∈ A)) ∧
    (∀ r, μ.real {X | (r,X) ∈ A} ≤ ξ) ∧
    ∀ ν : Measure (Fin m → ℝ), IsProbabilityMeasure ν → (ν.prod μ).real A ≤ ξ

def Inside (S : Scales) : Prop :=
  ∀ D d β ξ w : ℝ, 0 < d → d < D → β ∈ Ioo (0 : ℝ) 1 → 0 < ξ → 0 < w →
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, ∀ y : ℤ,
      ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ, UnderClocks.{u} fun μ =>
        LocalBound μ a t y (D*S.W t) ((D-d)*S.W t) (σ*S.B t) (w*S.W t) (β*t) ξ ends

end TetrominoDeposition.Sh.Upright.Cylinder

namespace TetrominoDeposition.Sh

open Shells.Variables

/-- V.3 from the earlier path estimates, the band weights and the
all-layer pair bound at the same scales. -/
def UprightInterior.{u} : Prop :=
  UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
    Upright.Speed.{u} g → Upright.FixedTails.{u} (g 0) S.B → Upright.OneScale.{u} (g 0) S →
    Upright.SupportBounds S g → Upright.SlabCosts.{u} S g → Upright.Intervals.{u} S (g 0) →
    Upright.Bands.Estimate.{u} S (g 0) → Upright.Priced.PairLayers.{u} S →
    Upright.Cylinder.Cover.{u} S ∧ Upright.Cylinder.Separation.{u} S ∧
      Upright.Cylinder.CloseLimit.{u} S (g 0) ∧ Upright.Cylinder.Inside.{u} S

end TetrominoDeposition.Sh
