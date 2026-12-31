/-
Le Chen. Product weights collected on both exterior bands. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.MiddleCuts
public import TetrominoDeposition.Shells.Interior.Weighted

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open scoped Classical

variable {X : AxisZ} {a t u U v V s l d speed : ℝ} {k : ℕ} {J : Set ℤ}
  {p : History} {L R : Label}

def OnBands (u U v V speed d : ℝ) (J : Set ℤ) (X : AxisZ) (p : History) : Prop :=
  p.Confined none J ∧
  BoxCrossing speed u U d J X (p.restrict (before u) (after U)) ∧
  BoxCrossing speed v V d J X (p.restrict (before v) (after V))

lemma collects_full (hx : Cutting X) (hp : p.Valid X none)
    (hw : p.Within (before u) (after U)) (hf : L.Fits u U J k)
    (hl : L.Covers u U speed d J X)
    (hc : BoxCrossing speed u U d J X (p.restrict (before u) (after U))) :
    L.Collects u U p := by
  have he (i) := (hx.1 p none hp _ _ (.inl rfl) (.inr (.inl rfl)) hw).2 _
    (hf.1 i).1.2
  simpa only [Label.Collects,he] using hl _ hc

lemma collects_product (hf : L.Fits u U J k) (hg : R.Fits v V J k)
    (hl : L.Collects u U p) (hr : R.Collects v V p)
    (P : Fin L.1 × Fin R.1 → Prop)
    (h : ∀ i j, p.site (L.cut u U i) = L.pos i →
      p.site (R.cut v V j) = R.pos j → P (i,j)) :
    1 ≤ ∑ i, if P i then weights L R i else 0 := by
  unfold Label.Collects at hl hr
  refine (one_le_mul_of_one_le_of_one_le hl hr).trans ?_
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h₀ := weights_nonneg hf hg (i,j)
  by_cases hi : p.site (L.cut u U i) = L.pos i
  · by_cases hj : p.site (R.cut v V j) = R.pos j
    · rw [ite_eq_left hi,ite_eq_left hj,ite_eq_left (h i j hi hj)]
      exact le_rfl
    · rw [ite_eq_right hj,mul_zero]
      exact ite_nonneg h₀ le_rfl
  · rw [ite_eq_right hi,zero_mul]
    exact ite_nonneg h₀ le_rfl

end TetrominoDeposition.Shells.Interior
