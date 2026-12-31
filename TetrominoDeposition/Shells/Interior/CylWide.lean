/-
Le Chen. Conditional diameter control on the chosen piece. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

def TooWide {m : ℕ} (a T y W w b s l h : ℝ) (e : Fin m → ℤ × ℤ)
    (r : Fin m → ℝ) (X : AxisZ) : Prop :=
  ExitPiece s l y W w X ∧
    ∃ p q, Retained a T y W w b e r X p ∧ Retained a T y W w b e r X q ∧
      ¬ (cylPiece s l p).Close (cylPiece s l q) none h

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
  {m : ℕ} {a T y W w s l b b' h δ : ℝ}

/-- The only conditioning is on the two exterior tables. The inclusion
of tested paths is used on the connection event, after the probability
bound on the priced problem. -/
lemma cyl_wide (hext : ExteriorTest D.μ) (hs : Slice a T s l)
    (hd : 0 ≤ δ) (hb : b ≤ b') (hp : PriceBound D.μ s l y w b' h δ)
    (e : Fin m → ℤ × ℤ) (r : Fin m → ℝ) :
    D.law.real {ω | TooWide a T y W w b s l h e r (D.read ω)} ≤ δ := by
  obtain ⟨L,hL,hU⟩ := table_cells (a := before a) (b := before s)
    (show a-1 ≤ a by linarith) (le_refl s) (siteWindow y W)
  obtain ⟨R,hR,hV⟩ := table_cells (a := after (s+l)) (b := after (a+T))
    (le_refl (s+l)) (show a+T ≤ a+T+1 by linarith) (siteWindow y W)
  choose E hE using fun U V => local_spread D hp U V e r
  have hA := hext (by linarith [hs.left] : a-1 < s)
    (by linarith [hs.pos] : s < s+l) (by linarith [hs.right] : s+l < a+T+1)
    hd L R E hL hR (fun i j => ⟨(hE i j).1,(hE i j).2.1⟩)
  have hm : MeasurableSet (⋃ i, ⋃ j, L i ∩ R j ∩ E i j) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      (((hL.1 i).1).inter (hR.1 j).1).inter (hE i j).1.1
  rw [D.transport hm] at hA
  refine le_trans ?_ hA
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω hf
  obtain ⟨he,p,q,ha,hc,hw⟩ := hf
  obtain ⟨U,V,h⟩ := cyl_ledger hs (D.cut _ hω.1) hω.2 he
  refine mem_iUnion.mpr ⟨U,mem_iUnion.mpr ⟨V,
    ⟨((hU U).2 _ hω.1).mpr h.firstTable,((hV V).2 _ hω.1).mpr h.lastTable⟩,
    ((hE U V).2.2.2 _ hω.1).mpr ⟨_,_,?_,?_,hw⟩⟩⟩
  · obtain ⟨d,ha',hd'⟩ := h.retain ha
    exact ⟨d,ha',hd'.trans hb⟩
  obtain ⟨d,hc',hd'⟩ := h.retain hc
  exact ⟨d,hc',hd'.trans hb⟩

end TetrominoDeposition.Shells.Interior
