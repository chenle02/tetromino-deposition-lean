/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. Regular radii. Adapted from Sh.Refill.Grid (SQ2).
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

lemma nearest {r : ℝ} (hr : 0 < r) (x : ℝ) :
    |x - (⌊x/r + 1/2⌋ : ℝ)*r| ≤ r/2 := by
  have h₁ := Int.floor_le (x/r + 1/2)
  have h₂ := Int.lt_floor_add_one (x/r + 1/2)
  have h₃ := (le_div_iff₀ hr).mp (show (⌊x/r+1/2⌋:ℝ)-1/2 ≤ x/r by linarith)
  have h₄ := (div_lt_iff₀ hr).mp (show x/r < (⌊x/r+1/2⌋:ℝ)+1/2 by linarith)
  rw [abs_le];constructor <;> linarith

lemma distances {S : Scales} {r : ℝ} (o : Cut) (hr : 16 ≤ r) (hw : 1 ≤ S.W r) :
    |o.1-(centre S o r).1| ≤ r/8 ∧ |(o.2:ℝ)-(centre S o r).2| ≤ S.W r := by
  unfold centre
  dsimp only
  constructor
  · have h := abs_le.mp (nearest (show 0 < r/8 by linarith) (⌊o.1⌋:ℝ))
    rw [abs_le];constructor <;> linarith [Int.floor_le o.1,Int.lt_floor_add_one o.1]
  · rw [Int.cast_mul]
    exact (nearest (show 0 < (⌈S.W r⌉:ℝ) by linarith [Int.le_ceil (S.W r)]) _).trans
      (by linarith [Int.ceil_lt_add_one (S.W r)])

def origins (d : Data) : Finset (ℤ × ℤ) :=
  Finset.Icc 0 ⌊(d.H:ℝ)⌋ ×ˢ Finset.Icc (-⌊d.n^(4:ℝ)⌋) ⌊d.n^(4:ℝ)⌋

def origin (o : Cut) : ℤ × ℤ := (⌊o.1⌋,o.2)

variable {d : Data} {S : Scales} {ρ ζ : ℝ}

lemma mem_origins (hd : Regime S ρ ζ d) {o : Cut} (ho : o ∈ bulk d.n d.H ρ) :
    origin o ∈ origins d := by
  have hn := hd.1.1
  have h₁ := ho.1
  have h₂ := ho.2.1
  have h₃ := abs_le.mp ho.2.2
  rw [origins,origin,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  exact ⟨⟨Int.floor_nonneg.mpr (le_trans (by positivity) h₁),
    Int.floor_mono (by linarith [show 0 ≤ (d.H:ℝ) from d.H.2])⟩,
    neg_le.mp (Int.le_floor.mpr (by push_cast; linarith)),Int.le_floor.mpr h₃.2⟩

lemma origins_size (hd : Regime S ρ ζ d) (hz : ζ ≤ 1) :
    ((origins d).card:ℝ) ≤ 6*d.n^(6:ℝ) := by
  have hn := hd.1.1
  have hn' := zero_lt_one.trans_le hn
  have ht : (d.H:ℝ) ≤ d.n^(2:ℝ) :=
    hd.2.1.1.trans_le (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
  have ht' : 0 ≤ ⌊(d.H:ℝ)⌋ := Int.floor_nonneg.mpr d.H.2
  have hu : 1 ≤ d.n^(4:ℝ) := Real.one_le_rpow hn (by norm_num)
  have hu' : 0 ≤ ⌊d.n^(4:ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
  rw [origins,Finset.card_product,Int.card_Icc,Int.card_Icc,Nat.cast_mul]
  rw [← Int.cast_natCast, ← Int.cast_natCast (R := ℝ) (Int.toNat _),
    Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
  push_cast
  calc _ ≤ 2*d.n^(2:ℝ) * (3*d.n^(4:ℝ)) := by
          refine mul_le_mul ?_ ?_ ?_ (by positivity)
          · linarith [Int.floor_le (d.H:ℝ),Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 2)]
          · linarith [Int.floor_le (d.n^(4:ℝ))]
          · linarith [show (0:ℝ) ≤ ⌊d.n^(4:ℝ)⌋ by exact_mod_cast hu']
       _ = _ := by
          rw [show (6:ℝ) = 2+4 by norm_num,Real.rpow_add hn']
          ring

end TetrominoDeposition.Sh.Upright.Refill
