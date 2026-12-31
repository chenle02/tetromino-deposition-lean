/-
Le Chen. One late age and one pair of prices for every deterministic slab and centre. Book,
Chapter 16 (E:tt-change-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDrop.Reader
public import TetrominoDeposition.Cell.PhysicalStrictDrop.Geometric
public import TetrominoDeposition.Cell.PhysicalStrictDrop.Loss
public import TetrominoDeposition.Cell.PhysicalStrictDrop.Prices
public import TetrominoDeposition.Cell.PhysicalExcess.Closure
public import TetrominoDeposition.Cell.PhysicalConfinement.Closure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TetrominoDeposition.Cell.PhysicalStrictDrop

open Graphical

/-- The strip parameters precede both prices. The two strong estimates
then determine the last tolerances and a common cutoff for confinement. -/
lemma select_age.{u} (m : PhysicalModulus.{u}) {α : unitInterval} (ha : 0 < (α:ℝ))
    {v B : ℝ → ℝ} (pb : PhysicalScaleProps v B) (fb : FixedTailBounds.{u} α v B)
    (sf : ScaleShortfallInput.{u} α v B) (sm : FlatSpatialMoments.{u} α)
    (hno : ¬ ∃ J : ℝ, 1 < J ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ T : ℝ, ∀ s : ℝ, T ≤ s →
      (B (J * s)) ^ 2 / (J * s) ≤ θ * ((B s) ^ 2 / s)) :
    ∃ (t : Time) (ζ p l θ δ r : ℝ) (G : Reader),
      0 < (t:ℝ) ∧ 0 < ζ ∧ 1 < p ∧ 0 < l ∧ 0 < θ ∧ 0 < r ∧ r < 1 ∧
      rate θ δ l ζ = ENNReal.ofReal r ∧ Reads G t (v 0) (B t) ζ p l ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M → Loss P N M G θ δ := by
  obtain ⟨K,ζ,θ,δ,C,T,_,hz,hz',ht,hd,hd',hc,_,hstrip⟩ :=
    physicalStripCost m α ha v B pb fb sf sm
  obtain ⟨l,r,hl,hr,hr',hrate⟩ := choose_change ht hd hd' hz
  obtain ⟨p,hp,hpl,h₁⟩ := choose_price (C := C) ht hd hz hl
  have hp₀ := zero_lt_one.trans hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,strong,_⟩ := m α ha v B pb fb sf
  obtain ⟨C₂,T₂,hc₂,_,hlo⟩ := strong (2*(p+l)) (θ/2) (by positivity) (by positivity)
  obtain ⟨C₄,T₄,hc₄,_,hex⟩ := strong (p+l) (2*θ) (by positivity) (by positivity)
  obtain ⟨L,e,ε,a,hL,he,hε,ha',h₂,h₃,h₄⟩ :=
    choose_tolerance (C₂ := C₂) ht hd hd' hp₀ hl hc₄
  obtain ⟨T₁,hwide⟩ := PhysicalConfinement.wide_strip pb.2.2.2.1 hz
  obtain ⟨t,hage,hconf⟩ := physicalConfinement m physicalExcess α ha v B pb fb sf sm hno
    ζ L e ε (max (max T T₁) (max T₂ T₄)) hz hz' hL he hε
  simp only [max_le_iff] at hage
  obtain ⟨h0,⟨hT,hT₁⟩,hT₂,hT₄⟩ := hage
  have hpos := zero_lt_one.trans_le h0
  have hb := pb.1 _ hpos
  obtain ⟨G,hg⟩ := reader_exists t (v 0) (B t) ζ p l hb (hwide t hT₁).le hl
  refine ⟨t,ζ,p,l,θ,δ,r,G,hpos,hz,hp,hl,ht,hr,hr',hrate,hg,?_⟩
  intro Ω _ P _ N M hm w z
  obtain ⟨E,hE,hP,hgood⟩ := hconf Ω P N M hm w z
  obtain ⟨Y,hY⟩ := hstrip Ω P N M hm w t hT
  obtain ⟨my,ay,_,_,by',H,mh,ah,bh⟩ := hY z
  obtain ⟨H₂,m₂,a₂,b₂⟩ := hlo Ω P N M hm z w t hT₂
  obtain ⟨H₄,m₄,a₄,b₄⟩ := hex Ω P N M hm z w t hT₄
  exact slab_loss hm hg hb hz hz' hl hpl ht hd hd' he hc hc₂ hc₄ ha'
    h₁ h₂ h₃ h₄ hE hP hgood my ay by' mh ah bh m₂ a₂ b₂ m₄ a₄ b₄

end TetrominoDeposition.Cell.PhysicalStrictDrop
