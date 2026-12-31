/-
Le Chen. P:sh-chord A4c. Counting visits to closed halos and travel between them. Book,
Chapters 14 and 20. Adapted from Cell/StripTravelLabels, StripTravelCuts and
StripGridGeometry.
-/
module

public import TetrominoDeposition.Cell.StripGridBlocks
public import TetrominoDeposition.Cell.StripTravelCount
public import TetrominoDeposition.Cell.StripTravelSteps

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Link.Marked.Grid

open Cell
open Cell.StripTravel (label label_mem)
open Cell.StripGrid (index_lt blocks)

variable {n p W : ℕ} {d w C A x y : ℝ} {i j : ℤ}

/-- The halo may reach four sites beyond either edge of the integer strip. -/
def band (W : ℕ) (i : ℤ) := Icc ((i:ℝ)*W-4) (((i:ℝ)+1)*W+4)

def allowance (W : ℕ) (d : ℝ) : ℕ := 12 + ⌈d / (W:ℝ)⌉₊

lemma span (hW : 0 < (W:ℝ)) (hx : x ∈ band W i) (hy : y ∈ band W j)
    (hd : |x-y| ≤ d) : i - j + 1 ≤ (allowance W d : ℤ) := by
  have h : 1 ≤ W := Nat.succ_le_iff.mpr (by exact_mod_cast hW)
  have h₁ : (1:ℝ) ≤ W := by exact_mod_cast h
  have hs : (i:ℝ) - j + 1 - 12 ≤ d / (W:ℝ) := by
    rw [le_div_iff₀ hW]
    linarith only [hx.1,hy.2,(abs_le.mp hd).2,h₁]
  have hf : (i:ℝ) - j + 1 ≤ (allowance W d:ℝ) := by
    unfold allowance
    push_cast
    linarith only [hs,Nat.le_ceil (d / (W:ℝ))]
  exact_mod_cast hf

lemma label_band (hW : 0 < (W:ℝ)) (x : ℝ) : x ∈ band W (label W x) := by
  obtain ⟨h₁,h₂⟩ := label_mem hW x
  exact ⟨by linarith,by linarith⟩

lemma distance (hW : 0 < (W:ℝ)) (hx : x ∈ band W i) (hd : |x-y| ≤ d) :
    (i - label W y).natAbs ≤ allowance W d := by
  have hy := label_band hW y
  have hf := span hW hx hy hd
  have hb := span hW hy hx ((abs_sub_comm y x).le.trans hd)
  omega

lemma allowance_le (hw : 0 < w) (hW : w ≤ W) (hd : 0 ≤ d) :
    (allowance W d:ℝ) ≤ 13 * (1 + d/w) := by
  have h := div_nonneg hd (hw.le.trans hW)
  have hdw := div_le_div_of_nonneg_left hd hw hW
  unfold allowance
  push_cast
  linarith [Nat.ceil_lt_add_one h]

/-- Label a shared cut by the strip containing it. Each displacement
uses the two selected children and the intervening cuts. -/
lemma grouped (hw : 0 < w) (hW : w ≤ W)
    (Z : ℕ → Set ℝ) (y d : ℕ → ℝ) (E : Fin p → Fin n → Set ℤ)
    (hs : (∑ j ∈ Finset.range (p*n), (1+d j/w)) ≤ C*A*(p*n:ℕ))
    (hd : ∀ j < p*n, 0 ≤ d j ∧ y j ∈ Z j ∧ y (j+1) ∈ Z j ∧
      ∀ x ∈ Z j, ∀ z ∈ Z j, |x-z| ≤ d j)
    (he : ∀ h i, ∀ k ∈ E h i, ∃ x ∈ Z (h.val*n+i.val), x ∈ band W k) :
    ∃ ℓ : Fin p → Fin n → ℕ, (∑ h, ∑ i, (ℓ h i:ℝ)) ≤ 13*C*A*p*n ∧
      ∀ h, (∀ i, (E h i).Finite ∧ (E h i).ncard ≤ ℓ h i) ∧
        ∀ j : ℕ, ∀ f : Fin (j+1) → Fin n, StrictMono f →
          ∀ x : Fin (j+1) → ℤ, (∀ i, x i ∈ E h (f i)) →
            (∑ i : Fin j, (x i.succ - x i.castSucc).natAbs) ≤ 2 * ∑ i, ℓ h i := by
  have hW' := hw.trans_le hW
  refine ⟨fun h i => allowance W (d (h.val*n+i.val)),?_,?_⟩
  · rw [← blocks p n (fun j => 1+d j/w)] at hs
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 13)).trans_eq
      (by push_cast; ring))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => allowance_le hw hW (hd _ (index_lt h i)).1
  intro h
  constructor
  · intro i
    apply StripTravel.size
    intro k hk l hl
    obtain ⟨x,hx,hk'⟩ := he h i k hk
    obtain ⟨z,hz,hl'⟩ := he h i l hl
    exact span hW' hk' hl' ((hd _ (index_lt h i)).2.2.2 x hx z hz)
  intro j f hf x hx
  apply StripTravel.travel (a := fun i => label W (y (h.val*n+i.val))) _ hf
  · intro i
    obtain ⟨_,hp,hq,hdiam⟩ := hd _ (index_lt h (f i))
    obtain ⟨z,hz,hi⟩ := he h (f i) _ (hx i)
    exact ⟨distance hW' hi (hdiam z hz _ hp),distance hW' hi (hdiam z hz _ hq)⟩
  intro i
  obtain ⟨_,hp,hq,hdiam⟩ := hd _ (index_lt h i)
  exact distance hW' (label_band hW' _) (hdiam _ hq _ hp)

end TetrominoDeposition.Sh.Link.Marked.Grid
