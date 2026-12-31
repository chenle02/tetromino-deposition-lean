/- Le Chen. A4. Deterministic packing for arbitrary spaced centres.
Half-open cells let centres meet the separation bound with equality. -/
module

public import TetrominoDeposition.Sh.CutMass.SuppliesTarget
public import TetrominoDeposition.Shells.Diameter.GridCover
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Shells.Diameter (grid grid_mem)

variable {S : Scales} {r W K : ℝ} {a z : Point} {F J : Finset Point}

private lemma floor_range {x B : ℝ} (hW : 0 < W) (hx : |x| ≤ B*W) :
    ⌊x/W⌋ ∈ grid (B+1) := by
  rw [grid_mem,abs_le]
  have h₁ : -(B*W) ≤ x := (abs_le.mp hx).1
  rw [← neg_mul] at h₁
  have hl := (le_div_iff₀ hW).mpr h₁
  have hu := (div_le_iff₀ hW).mpr (abs_le.mp hx).2
  constructor <;> linarith only [Int.floor_le (x/W),Int.lt_floor_add_one (x/W),hl,hu]

private lemma same_cell {x y b : ℝ} (hW : 0 < W) (he : ⌊(x-b)/W⌋ = ⌊(y-b)/W⌋) :
    |x-y| < W := by
  have hy := Int.floor_le ((y-b)/W)
  have hy' := Int.lt_floor_add_one ((y-b)/W)
  rw [← he] at hy hy'
  have xl := (le_div_iff₀ hW).mp (Int.floor_le ((x-b)/W))
  have xu := (div_lt_iff₀ hW).mp (Int.lt_floor_add_one ((x-b)/W))
  have yl := (le_div_iff₀ hW).mp hy
  have yu := (div_lt_iff₀ hW).mp hy'
  rw [abs_lt]
  constructor <;> linarith only [xl,xu,yl,yu]

def capacity (K : ℝ) : ℕ := (grid (3+1)).card * (grid (K+4+1)).card

def Nearby (r W K : ℝ) (a z : Point) : Prop :=
  |z.1-a.1| ≤ 3*r ∧ |(z.2 : ℝ)-a.2| ≤ (K+4)*W

lemma packed (hr : 0 < r) (hW : 0 < S.W r) (hF : Spaced S r F)
    (hJ : J ⊆ F) (h : ∀ z ∈ J, Nearby r (S.W r) K a z) :
    J.card ≤ capacity K := by
  let f := fun z : Point => (⌊(z.1-a.1)/r⌋,⌊((z.2 : ℝ)-a.2)/S.W r⌋)
  rw [capacity,← Finset.card_product]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro z hz
    exact Finset.mem_product.mpr ⟨floor_range hr (h z hz).1,floor_range hW (h z hz).2⟩
  · intro x hx y hy he
    by_contra hxy
    rcases hF (hJ hx) (hJ hy) hxy with ht|hs
    · exact ht.not_gt (same_cell (b := a.1) hr (congrArg Prod.fst he))
    · exact hs.not_gt (same_cell (b := (a.2 : ℝ)) hW (congrArg Prod.snd he))

def Overlap (r W : ℝ) (a z : Point) : Prop :=
  ∃ t x : ℝ, t ∈ Icc a.1 (a.1+r) ∧ |x-a.2| ≤ 4*W ∧
    t ∈ Icc z.1 (z.1+r) ∧ |x-z.2| ≤ 4*W

lemma overlap_near (hr : 0 < r) (hW : 0 < W) (hK : 10 ≤ K) (h : Overlap r W a z) :
    Nearby r W K a z := by
  obtain ⟨t,x,⟨ha,hb⟩,hx,⟨hc,hd⟩,hy⟩ := h
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  have hk := mul_le_mul_of_nonneg_right hK hW.le
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  obtain ⟨h₃,h₄⟩ := abs_le.mp hy
  rw [abs_le]
  constructor <;> linarith

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
