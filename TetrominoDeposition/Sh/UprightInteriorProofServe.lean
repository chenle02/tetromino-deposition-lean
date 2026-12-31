/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Product weights
on the two wings serve all near-optimal midpoints. Adapted from Shells, Interior.MiddleVertex,
Interior.MiddleCollect, Interior.MiddleServe.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofLabels
public import TetrominoDeposition.Sh.UprightInteriorProofVertices
public import TetrominoDeposition.Sh.UprightInteriorProofWide

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section MiddleVertex

variable {a t u U v V s l y w b : ℝ} {J : Set ℤ} {c e : Layer}
  {X : AxisZ} {F G : CylTable} {p : History}

lemma cutVertex (h : MiddleCuts a t u U v V s l)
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

end MiddleVertex

section MiddleCollect

open scoped Classical

variable {X : AxisZ} {a t u U v V s l d speed : ℝ} {k : ℕ} {J : Set ℤ}
  {p : History} {L R : Label}

def OnBands (u U v V speed d : ℝ) (J : Set ℤ) (X : AxisZ) (p : History) : Prop :=
  p.Confined none J ∧
  BoxCrossing speed u U d J X (p.restrict (before u) (after U)) ∧
  BoxCrossing speed v V d J X (p.restrict (before v) (after V))

lemma collects_full (hx : Cutting X) (hp : p.Valid X none)
    (hw : p.Within (before u) (after U)) (hf : L.Fits u U J k)
    (hl : LabelCovers L u U speed d J X)
    (hc : BoxCrossing speed u U d J X (p.restrict (before u) (after U))) :
    L.Collects u U p := by
  have he (i) := (hx.1 p none hp _ _ (.inl rfl) (.inr (.inl rfl)) hw).2 _
    (hf.1 i).1.2
  simpa only [Label.Collects,he] using hl _ hc

end MiddleCollect

section MiddleServe

open scoped Classical

def prices (J : Set ℤ) (L R : BandData) (i : Indices L R) : Price :=
  vertexPrice (L.1.pos i.1) (R.1.pos i.2) J (L.2 i.1) (R.2 i.2)

def Serves (s l b : ℝ) (J : Set ℤ) (L R : BandData) (X : AxisZ) (m : Layer)
    (z : ℤ) (i : Indices L R) : Prop :=
  ∃ q, Contender (slab s l X) (prices J L R i) b q ∧ q.On none m ∧ q.site m = z

variable {X : AxisZ} {a t u U v V s l d speed y w b : ℝ} {k : ℕ} {J : Set ℤ}
  {p : History} {L R : BandData}

lemma cutServes (h : MiddleCuts a t u U v V s l)
    (hx : Cutting X) (hf : FiniteSearch X)
    (hl : Match u U speed d id (fun _ => before s) J k L X)
    (hr : Match v V speed d (fun _ => after (s+l)) id J k R X)
    (hp : Own a t y w b X p) (hb : OnBands u U v V speed d J X p) :
    1 ≤ ∑ i, if Serves s l b J L R X (middle a t) (p.site (middle a t)) i
      then weights L.1 R.1 i else 0 := by
  have hs := contender_slab hp.2.2
  have h₁ := h.within hs (c := before u) (e := after V)
    ⟨.inl rfl,le_rfl,Prod.Lex.le_iff.mpr (.inl h.first)⟩
    ⟨.inr (.inl rfl),Prod.Lex.le_iff.mpr (.inl h.last),le_rfl⟩
  have h₂ : after U ≤ before v := Prod.Lex.le_iff.mpr
    (.inl (h.gap.trans ((h.pre.trans h.post).trans h.gap')))
  have hu : before u ≤ after U := Prod.Lex.le_iff.mpr (.inl h.first)
  have hv : before v ≤ after V := Prod.Lex.le_iff.mpr (.inl h.last)
  have cl := collects_full hx hs.1 ⟨h₁.1,hu,h₂.trans (hv.trans h₁.2.2)⟩ hl.1 hl.2.1 hb.2.1
  have cr := collects_full hx hs.1 ⟨h₁.1.trans (hu.trans h₂),hv,h₁.2.2⟩ hr.1 hr.2.1 hb.2.2
  refine collects_product hl.1 hr.1 cl cr _ fun i j hi hj => ?_
  have hh := cutVertex h hx hf hp hb.1 (hl.1.1 i).1 (hr.1.1 j).1 (hl.2.2 i) (hr.2.2 j)
  rw [hi,hj] at hh
  exact hh

end MiddleServe

end TetrominoDeposition.Shells.Interior.BarIn
