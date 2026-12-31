/-
Le Chen. A fixed integer center for each occupied bin controls both endpoint pairs. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.TwinChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab spliceFace splicePanel)
open Variables (Scales)

/-- The center is chosen deterministically, with no lower cutoff on the bin width. -/
def binCenter (W : ℝ) (i : ℤ) : ℤ := by
  classical
  exact if h : ∃ x : ℤ, (x:ℝ) ∈ Ico (i*W) (i*W+W) then h.choose else 0

lemma binCenter_mem {W : ℝ} {i x : ℤ} (h : (x:ℝ) ∈ Ico (i*W) (i*W+W)) :
    (binCenter W i:ℝ) ∈ Ico (i*W) (i*W+W) := by
  have hx : ∃ x : ℤ, (x:ℝ) ∈ Ico (i*W) (i*W+W) := ⟨x,h⟩
  rw [binCenter,dite_eq_left hx]
  exact hx.choose_spec

def twinRadius (U : ℝ) := 4*U+4

variable {m j : ℕ} {W U : ℝ} {p : ℕ → History} {q : History}

lemma twin_window (hw : 0 < W) (hU : 0 < U) (hj : j < m)
    (hc : ∀ j, j+1 < m → (p j).finish = (p (j+1)).start)
    (hr : jumpSize (Diameter.binPath W p) j ≤ 4*U)
    (hx : |((p j).start:ℝ)-q.start| ≤ W) (hy : |((p j).finish:ℝ)-q.finish| ≤ W) :
    let Z := siteWindow (binCenter W (Diameter.binPath W p j)) (twinRadius U * W)
    (p j).start ∈ Z ∧ (p j).finish ∈ Z ∧ q.start ∈ Z ∧ q.finish ∈ Z := by
  let b := Diameter.binPath W p
  have hs := Diameter.bin_contains hc hw hj
  have hz := binCenter_mem hs
  have he : ((p j).finish:ℝ) ∈ Ico ((b (j+1):ℝ)*W) ((b (j+1):ℝ)*W+W) := by
    rw [show b (j+1) = ⌊((p j).finish:ℝ)/W⌋ from rfl,← add_one_mul]
    exact ⟨(le_div_iff₀ hw).mp (Int.floor_le _),(div_lt_iff₀ hw).mp (Int.lt_floor_add_one _)⟩
  have hd : |(b (j+1):ℝ)*W - b j*W| ≤ 4*U*W := by
    rw [← sub_mul,abs_mul,abs_of_pos hw]
    exact mul_le_mul_of_nonneg_right hr hw.le
  have hw' : 0 < U*W := mul_pos hU hw
  simp only [mem_Ico] at hs he hz
  simp only [abs_le] at hd hx hy
  unfold b at hd he
  dsimp only [siteWindow,mem_ofPred_eq,twinRadius]
  simp only [abs_le]
  constructor
  · constructor <;> linarith only [hs,hz,hw',hw]
  refine ⟨?_,?_,?_⟩
  · constructor <;> linarith only [he,hz,hd,hw]
  · constructor <;> linarith only [hs,hz,hx,hw',hw]
  · constructor <;> linarith only [he,hz,hd,hy,hw]

end TetrominoDeposition.Shells.Interior
