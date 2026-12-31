/-
Le Chen. Rounding the retained sites down to full blocks. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.GaussianTarget
public import Mathlib.Data.Int.Interval

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Gaussian

/-- The left endpoint of the length-d grid interval containing i. -/
def gridRound (d : ℕ) (i : ℤ) : ℤ := i / d * d

variable {n d : ℕ} {i : ℤ} {I : Finset ℤ}

lemma gridRound_bounds (hd : 1 ≤ d) (i : ℤ) :
    gridRound d i ≤ i ∧ i < gridRound d i + d := by
  have hp : 0 < (d:ℤ) := by omega
  refine ⟨Int.ediv_mul_le i hp.ne', ?_⟩
  have he := Int.emod_add_ediv_mul i (d:ℤ)
  have hr := Int.emod_lt_of_pos i hp
  unfold gridRound
  omega

lemma gridRound_mem (hd : 1 ≤ d) (hdn : d ≤ n) (hi : i ∈ radius n) :
    gridRound d i ∈ Finset.Icc (-2*(n:ℤ)) n := by
  obtain ⟨hl,hu⟩ := gridRound_bounds hd i
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Icc.mp hi
  exact Finset.mem_Icc.mpr ⟨by omega, hl.trans hi₂⟩

/-- Counting the possible quotients handles negative sites and the two
partially occupied intervals at the ends of the window. -/
lemma gridRound_card (hd : 1 ≤ d) (hdn : d ≤ n) (hI : I ⊆ radius n) :
    (I.image (gridRound d)).card * d ≤ 4*n := by
  have hp : 0 < (d:ℤ) := by omega
  have hq : Monotone (fun a : ℤ => a / d) := by
    intro a b hab
    exact (Int.le_ediv_iff_mul_le hp).mpr ((Int.ediv_mul_le a hp.ne').trans hab)
  let J := Finset.Icc ((-(n:ℤ)) / d) ((n:ℤ) / d)
  have hs : I.image (gridRound d) ⊆ J.image (fun a => a * (d:ℤ)) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (hI ha)
    exact Finset.mem_image.mpr ⟨a / d, Finset.mem_Icc.mpr ⟨hq hl,hq hu⟩, rfl⟩
  have hc : (I.image (gridRound d)).card ≤ J.card :=
    (Finset.card_le_card hs).trans Finset.card_image_le
  refine (Nat.mul_le_mul_right d hc).trans ?_
  have hcount : (J.card : ℤ) * d ≤ 4*(n:ℤ) := by
    have hl := (gridRound_bounds hd (-(n:ℤ))).2
    have hu := (gridRound_bounds hd n).1
    unfold gridRound at hl hu
    have hle : (-(n:ℤ)) / d ≤ (n:ℤ) / d := hq (by omega : -(n:ℤ) ≤ n)
    unfold J
    rw [Int.card_Icc_of_le ((-(n:ℤ)) / d) ((n:ℤ) / d) (by omega),
      sub_mul, add_mul, one_mul]
    omega
  exact_mod_cast hcount

end TetrominoDeposition.Gaussian
