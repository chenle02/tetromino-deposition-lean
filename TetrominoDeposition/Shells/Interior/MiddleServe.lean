/-
Le Chen. Each middle site collects unit mass from its priced problems. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.MiddleVertex
public import TetrominoDeposition.Shells.Interior.MiddleCollect

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open scoped Classical

abbrev Indices (L R : BandData) := Fin L.1.1 × Fin R.1.1

def prices (J : Set ℤ) (L R : BandData) (i : Indices L R) : Price :=
  vertexPrice (L.1.pos i.1) (R.1.pos i.2) J (L.2 i.1) (R.2 i.2)

def Serves (s l b : ℝ) (J : Set ℤ) (L R : BandData) (X : AxisZ) (m : Layer)
    (z : ℤ) (i : Indices L R) : Prop :=
  ∃ q, Contender (slab s l X) (prices J L R i) b q ∧ q.On none m ∧ q.site m = z

variable {X : AxisZ} {a t u U v V s l d speed y w b : ℝ} {k : ℕ} {J : Set ℤ}
  {p : History} {L R : BandData}

lemma MiddleCuts.serves (h : MiddleCuts a t u U v V s l)
    (hx : Cutting X) (hf : FiniteSearch X)
    (hl : Match u U speed d id (fun _ => before s) J k L X)
    (hr : Match v V speed d (fun _ => after (s+l)) id J k R X)
    (hp : Own a t y w b X p) (hb : OnBands u U v V speed d J X p) :
    1 ≤ ∑ i, if Serves s l b J L R X (middle a t) (p.site (middle a t)) i
      then weights L.1 R.1 i else 0 := by
  have hs := Diameter.contender_slab hp.2.2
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
  have hh := h.vertex hx hf hp hb.1 (hl.1.1 i).1 (hr.1.1 j).1 (hl.2.2 i) (hr.2.2 j)
  rw [hi,hj] at hh
  exact hh

end TetrominoDeposition.Shells.Interior
