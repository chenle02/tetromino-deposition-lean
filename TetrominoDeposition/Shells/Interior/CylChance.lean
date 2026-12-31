/-
Le Chen. The three exceptions for one piece. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylCost
public import TetrominoDeposition.Shells.Interior.CylWide
public import TetrominoDeposition.Shells.Interior.CylTogether

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
  {m : ℕ} {a T y W w s l b b' h δ K R : ℝ}

def SliceFail (a T y W w b s l h : ℝ) (e : Fin m → ℤ × ℤ)
    (r : Fin m → ℝ) (X : AxisZ) : Prop :=
  ExitPiece s l y W w X ∧ ¬ Together a T y W w b s l h e r X

lemma cyl_chance (hext : ExteriorTest D.μ) (hs : Slice a T s l)
    (hw : w ≤ K*D.W l) (hb : b ≤ D.B l) (hd : 0 ≤ δ) (hb' : b ≤ b')
    (hp : PriceBound D.μ s l y w b' h δ)
    (hc : D.law.real {ω | Costly D.S D.v s l y K R (D.read ω)} ≤ δ)
    (hf : ∃ E, Reads (ClosePair D.v s l y (max K R*D.W l) (max K R*D.B l) h) E ∧
      D.μ.real E ≤ δ) (e : Fin m → ℤ × ℤ) (r : Fin m → ℝ) :
    D.law.real {ω | SliceFail a T y W w b s l h e r (D.read ω)} ≤ 3*δ := by
  obtain ⟨E,hE,hδ⟩ := hf
  rw [D.transport hE.1] at hδ
  let U := {ω | TooWide a T y W w b s l h e r (D.read ω)}
  let V := {ω | Costly D.S D.v s l y K R (D.read ω)}
  let Z := {ω | D.read ω ∈ E}
  have h₁ : D.law.real U ≤ δ := cyl_wide D hext hs hd hb' hp e r
  have h₂ : D.law.real (U ∪ V ∪ Z) ≤ 3*δ := by
    refine (measureReal_union_le _ _).trans
      ((add_le_add ((measureReal_union_le _ _).trans (add_le_add h₁ hc)) hδ).trans_eq ?_)
    ring
  refine le_trans ?_ h₂
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω h'
  obtain ⟨he,hn⟩ := h'
  by_cases hu : ω ∈ U
  · exact .inl (.inl hu)
  by_cases hv : ω ∈ V
  · exact .inl (.inr hv)
  right
  apply (hE.2 _ hω.1).mpr
  by_contra hh
  apply hn
  intro p q ht hr
  have hclose : (cylPiece s l p).Close (cylPiece s l q) none h :=
    Classical.byContradiction fun hx => hu ⟨he,p,q,ht,hr,hx⟩
  have hcheap {p : History} (ht' : Retained a T y W w b e r (D.read ω) p) :=
    cyl_cheap (R := R) (v := D.v) (power_width_pos D.physical hs.pos)
      (D.physical.pos l hs.pos) hw hb hs (D.cut _ hω.1) hω.2 he hv ht'
  obtain ⟨hp₁,hp₂,hp₃⟩ := hcheap ht
  obtain ⟨hq₁,hq₂,hq₃⟩ := hcheap hr
  exact ⟨hclose,fun hdis => hh ⟨_,_,hp₁,hp₂,hp₃,hq₁,hq₂,hq₃,hdis,hclose⟩⟩

end TetrominoDeposition.Shells.Interior
