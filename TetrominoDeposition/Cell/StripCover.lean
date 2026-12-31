/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.SpatialUnion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {m : Marks} {i j k : ℤ} {f : Finset ℝ} {F J : ℝ} {t₀ t₁ t₂ : Time}

lemma weighted_cover {ι : Type*} {G : Set Ω} (I : Finset ι) (A : ι → Set Ω)
    (hi : G ⊆ ⋃ i ∈ I, A i) (ha : ∀ i ∈ I, P.real (A i)*p^2 ≤ B) :
    P.real G*p^2 ≤ (I.card:ℝ)*B := by
  refine (mul_le_mul_of_nonneg_right ((measureReal_mono hi (measure_ne_top P _)).trans
    (measureReal_biUnion_finset_le _ _)) (sq_nonneg p)).trans ?_
  rw [Finset.sum_mul,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum ha

lemma tile_strip (hJ : 0 ≤ J) (hD : 0 < D) (hB : 0 ≤ B) (X : ℝ)
    (hu : ∀ Y : ℝ, P.real (stripHigh N M v t s w D e Y)*p^2 ≤ B) :
    P.real (stripHigh N M v t s w J e X)*p^2 ≤ (J/D+1)*B := by
  let I := Finset.range (⌊J/D⌋₊+1)
  let G := fun i : ℕ => stripHigh N M v t s w D e (X+i*D)
  have h : (I.card:ℝ) ≤ J/D+1 := by
    simp only [I,Finset.card_range,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (div_nonneg hJ hD.le)) _
  refine le_trans (weighted_cover I G ?_ (fun i _ => hu _))
    (mul_le_mul_of_nonneg_right h hB)
  rintro ω ⟨z,hz,hh⟩
  let i := ⌊((z:ℝ)-X)/D⌋₊
  have hi : i ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith only [hz.2]) hD.le)))
  have hl : (i:ℝ)*D ≤ (z:ℝ)-X := (le_div_iff₀ hD).mp
    (Nat.floor_le (div_nonneg (sub_nonneg.mpr hz.1) hD.le))
  have hr : (z:ℝ)-X < ((i:ℝ)+1)*D := (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one _)
  exact mem_biUnion hi ⟨z,⟨by linarith,by linarith⟩,hh⟩

end Chord

end TetrominoDeposition.Cell
