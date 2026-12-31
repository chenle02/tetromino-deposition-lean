/-
Le Chen. Read the midpoint inside the priced central problem. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.MiddleCuts
public import TetrominoDeposition.Shells.Interior.ThroughContender

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (contender_slab)

variable {a t u U v V s l y w b : ℝ} {J : Set ℤ} {c e : Layer}
  {X : AxisZ} {F G : CylTable} {p : History}

lemma MiddleCuts.vertex (h : MiddleCuts a t u U v V s l)
    (hx : Cutting X) (hf : FiniteSearch X) (hp : Own a t y w b X p)
    (hw : p.Confined none J) (hc : ProbeIn u U c) (he : ProbeIn v V e)
    (hl : outerTable c (before s) J X F) (hr : outerTable (after (s+l)) e J X G) :
    ∃ q, Contender (slab s l X) (vertexPrice (p.site c) (p.site e) J F G) b q ∧
      q.On none (middle a t) ∧ q.site (middle a t) = p.site (middle a t) := by
  have hs := contender_slab hp.2.2
  have hu := h.within hs hc he
  have hv := h.inside hc he
  have hb := cyl_restrict hx hs.1 hw hc.1 he.1 hu
  have hq := vertex_contender hx hf hp hl hr hu hc.1 he.1 hv hb
  have hm := h.middle_on
  obtain ⟨h₁,h₂⟩ := hx.1 p none hs.1 c e hc.1 he.1 hu
  refine ⟨_,hq,⟨.inl rfl,hm⟩,?_⟩
  exact ((hx.1 _ none h₁.1 (before s) (after (s+l)) (.inl rfl)
    (.inr (.inl rfl)) hv).2 _ hm).trans
      (h₂ _ ⟨hv.1.trans hm.1,hm.2.trans hv.2.2⟩)

lemma own_mono {d : ℝ} (hp : Own a t y w b X p) (hd : b ≤ d) : Own a t y w d X p := by
  obtain ⟨hi,hj,r,hs,hr⟩ := hp
  exact ⟨hi,hj,r,hs,hr.trans hd⟩

end TetrominoDeposition.Shells.Interior
