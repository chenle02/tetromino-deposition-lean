/-
Le Chen. A diameter test indexed by two exterior tables. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

/-- A single deterministic piece, tested against all offers from
one fixed pair of exterior reward tables. -/
def localSpread (s l b h : ℝ) (f : Price) (X : AxisZ) : Prop :=
  ∃ p q, Contender (slab s l X) f b p ∧ Contender (slab s l X) f b q ∧
    ¬ p.Close q none h

def PriceBound (μ : Measure AxisZ) (s l y w b h δ : ℝ) : Prop :=
  ∀ (m : ℕ) (e : Fin m → ℤ × ℤ),
    (∀ i, (e i).1 ∈ siteWindow y w ∧ (e i).2 ∈ siteWindow y w) →
      Uniform μ δ (Wide s l b h (.pairs e))

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
  {m : ℕ} {y w s l b h δ : ℝ}

lemma local_spread (hs : PriceBound D.μ s l y w b h δ) (U V : CylTable)
    (e : Fin m → ℤ × ℤ) (r : Fin m → ℝ) :
    ∃ E, LocalSet s (s+l) E ∧ D.μ.real E ≤ δ ∧
      Reads (localSpread s l b h (cylOffers e r (siteWindow y w) U V)) E := by
  obtain ⟨n,e',r',hfit,he⟩ := cyl_offers_list e r (siteWindow y w) U V
  obtain ⟨E,hE,hL⟩ := local_wide s l b h (.pairs e') r'
  refine ⟨E,hL,uniform_reads D (hs n e' hfit) hE,hE.1,?_⟩
  intro X hX
  rw [hE.2 X hX,he]
  constructor
  · rintro ⟨c,p,q,hp,hq,h₁,h₂,hw⟩
    exact ⟨p,q,hp,hq,fun hh => hw.not_ge (hh c h₁ h₂)⟩
  rintro ⟨p,q,hp,hq,hh⟩
  unfold History.Close at hh
  push Not at hh
  obtain ⟨c,h₁,h₂,hw⟩ := hh
  exact ⟨c,p,q,hp,hq,h₁,h₂,hw⟩

end TetrominoDeposition.Shells.Interior
