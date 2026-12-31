/-
Le Chen. A covered field can hit only a bounded number of shifts. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.SepShift
public import TetrominoDeposition.Shells.Diameter.GridCover

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Diameter (grid grid_mem grid_card)

lemma sep_grid_lower {W : ℝ} (hW : 0 < W) : W ≤ ((grid W).card : ℝ) := by
  have hf : 0 ≤ ⌊W⌋ := Int.floor_nonneg.mpr hW.le
  have he : ((grid W).card : ℤ) = ⌊W⌋ + 1 - -⌊W⌋ :=
    Int.card_Icc_of_le (-⌊W⌋) ⌊W⌋ (by omega)
  have hc : ((grid W).card : ℝ) = (⌊W⌋:ℝ) + 1 - -(⌊W⌋:ℝ) := by exact_mod_cast he
  linarith only [hc,Int.lt_floor_add_one W,show (0:ℝ) ≤ ⌊W⌋ by exact_mod_cast hf]

lemma sep_count {M : ℕ} {a t y w d W h : ℝ} {X : AxisZ} (hh : 1 ≤ h)
    (hc : Covered M h (Mid a t y (w+W) d X)) (z : ℤ) (I : Finset ℤ)
    (hi : I ⊆ grid W) (he : ∀ j ∈ I, sepHit a t y w d h z (shiftAxis j X)) :
    (I.card : ℝ) ≤ M*(9*h) := by
  obtain ⟨L,hL⟩ := hc
  let A (q : Fin M) := (grid (3*h)).image (fun u => u+L q-z)
  have hs : I ⊆ Finset.univ.biUnion A := by
    intro j hj
    obtain ⟨i,hi',hn⟩ := he j hj
    obtain ⟨q,hl,hr⟩ := hL _ (sep_shift (grid_mem.mp (hi hj)) hi')
    refine Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨j+z-L q,grid_mem.mpr ?_,by omega⟩⟩
    rw [Int.cast_add] at hl hr
    obtain ⟨hnl,hnr⟩ := abs_le.mp hn
    rw [Int.cast_sub,Int.cast_add,abs_le]
    constructor <;> linarith
  have hb : I.card ≤ M*(grid (3*h)).card := by
    refine (Finset.card_le_card hs).trans ((Finset.card_biUnion_le).trans ?_)
    exact (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul])
  have hu : ((grid (3*h)).card : ℝ) ≤ 9*h := by
    linarith only [grid_card (show 1 ≤ 3*h by linarith)]
  exact (Nat.cast_le.mpr hb).trans (by rw [Nat.cast_mul]; gcongr)

end TetrominoDeposition.Shells.Interior
