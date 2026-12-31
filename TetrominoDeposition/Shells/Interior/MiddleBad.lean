/-
Le Chen. Bound the exceptional weight for a fixed pair of exterior observations. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.MiddleServe

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (Data Uniform Wide)

def Narrow (μ : Measure AxisZ) (s l b h δ : ℝ) (J : Set ℤ) : Prop :=
  ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ,
    (∀ i, (ends i).1 ∈ J ∧ (ends i).2 ∈ J) →
    Uniform μ δ (Wide s l b (h/2) (.pairs ends))

variable {Ω : Type*} [MeasurableSpace Ω] {s l b h δ a t u U v V : ℝ}
  {J : Set ℤ} {k : ℕ} {L R : BandData}

lemma middle_bad (D : Data Ω) (hn : Narrow D.μ s l b h δ J)
    (m : Layer) (L R : BandData) (i : Indices L R) :
    ∃ E, LocalSet s (s+l) E ∧ D.μ.real E ≤ δ ∧
      ∀ X, RegularAxis X → ∀ z x, Serves s l b J L R X m z i → Serves s l b J L R X m x i →
        X ∉ E → |(z:ℝ)-x| ≤ h/2 := by
  obtain ⟨n,f,r,hf,hr⟩ := vertex_price_list (L.1.pos i.1) (R.1.pos i.2) J (L.2 i.1) (R.2 i.2)
  obtain ⟨E,he,hl⟩ := local_wide s l b (h/2) (.pairs f) r
  refine ⟨E,hl,uniform_reads D (hn n f hf) he,?_⟩
  rintro X hx _ _ ⟨p,hp,hu,rfl⟩ ⟨q,hq,hv,rfl⟩ hout
  unfold prices at hp hq
  rw [hr] at hp hq
  exact le_of_not_gt fun hd => hout ((he.2 X hx).mpr ⟨m,p,q,hp,hq,hu,hv,hd⟩)

open scoped Classical in
def GoodMiddle (a t s l y w b h : ℝ) (J : Set ℤ) (k : ℕ) (L R : BandData) (X : AxisZ) : Prop :=
  (∀ z ∈ Mid a t y w b X, 1 ≤ ∑ i : Indices L R,
      if Serves s l b J L R X (middle a t) z i then weights L.1 R.1 i else 0) →
    Covered (2*k*k) h (Mid a t y w b X)

lemma middle_weight (D : Data Ω) (hn : Narrow D.μ s l b h (δ/(2*(k:ℝ)*k)) J)
    (hk : 0 < k) (hδ : 0 < δ) (hh : 0 < h)
    (hl : L.1.Fits u U J k) (hr : R.1.Fits v V J k) (a t y w : ℝ) :
    ∃ E, LocalSet s (s+l) E ∧ D.μ.real E ≤ δ ∧
      ∀ X, RegularAxis X → X ∉ E → GoodMiddle a t s l y w b h J k L R X := by
  choose A ha hb hc using middle_bad D hn (middle a t) L R
  obtain ⟨E,he,hd,hw⟩ := weighted_event L.1 R.1 hk hl hr hδ A (fun i => ⟨ha i,hb i⟩)
  refine ⟨E,he,hd,fun X hx ho hy => weighted_cover L.1 R.1 hk hl hr h hh _
    (Serves s l b J L R X (middle a t)) (fun i => X ∈ A i) hy ?_ (hw X ho)⟩
  exact fun z _ x _ i => hc i X hx z x

end TetrominoDeposition.Shells.Interior
