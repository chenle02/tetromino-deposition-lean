/-
Le Chen. The cost of a retained piece. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylCut
public import TetrominoDeposition.Shells.Diameter.SpliceSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {s l y K R : ℝ} {X : AxisZ} {S : Scales} {v : ℝ} {p : History}

def Costly (S : Scales) (v s l y K R : ℝ) (X : AxisZ) : Prop :=
  ∃ p, Own s l y (K*S.W l) (S.B l) X p ∧ ¬ RangeCost S v (l/8) R p

lemma cyl_cost (hl : 0 < l) (hc : Cutting X) (hp : slab s l X p)
    (hr : RangeCost S v (l/8) R p) : p.cost v ≤ R*S.B l := by
  have hh := hp.1.2.2.1
  have h₁ : p.On none p.first := ⟨hp.1.1,le_rfl,hh⟩
  have h₂ : p.On none p.last := ⟨hp.1.2.1,hh,le_rfl⟩
  have he : time p.last - time p.first = l := by
    rw [hp.2.1,hp.2.2]
    exact add_sub_cancel_left _ _
  have hm := hr p.first p.last h₁ h₂ hh (by rw [he]; linarith)
  have hw := hm.1
  rw [he] at hw
  have ht := splice_cost hc hp.1 hp.1.1 hp.1.2.1 ⟨le_rfl,hh,le_rfl⟩ v
  rw [splice_cost_zero hc hp.1 h₁,splice_cost_zero hc hp.1 h₂,zero_add,add_zero] at ht
  exact (ht.trans_le (le_abs_self _)).trans hw

lemma cyl_cheap {a T W w b : ℝ} {m : ℕ} {e : Fin m → ℤ × ℤ} {r : Fin m → ℝ}
    (hW : 0 < S.W l) (hB : 0 < S.B l) (hw : w ≤ K*S.W l) (hb : b ≤ S.B l)
    (hs : Slice a T s l) (hc : Cutting X) (hf : FiniteSearch X)
    (he : ExitPiece s l y W w X) (hn : ¬ Costly S v s l y K R X)
    (hp : Retained a T y W w b e r X p) :
    slab s l X (cylPiece s l p) ∧ (cylPiece s l p).start ∈ siteWindow y (max K R*S.W l) ∧
      (cylPiece s l p).cost v ≤ max K R*S.B l := by
  have ho := cyl_control hw hb hs hc hf he hp
  have hr := of_not_not (fun h => hn ⟨_,ho,h⟩)
  have ht := (hs.restrict hc (cyl_slab hp)).1
  exact ⟨ht,le_trans ho.1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hW.le),
    (cyl_cost hs.pos hc ht hr).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hB.le)⟩

end TetrominoDeposition.Shells.Interior
