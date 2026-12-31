/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.LevelPair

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

structure RangeTests (v : ℝ → ℝ) (a b L h R : ℝ) (F : Finset ℝ) : Prop where
  own : b ∈ F
  card : (F.card:ℝ) ≤ 3*R^4
  slopes : ∀ w ∈ F, rangeSlope v a b L h R w
  detect : ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ R^4 → ∀ Y,
    (∀ w ∈ F, tiltGain v b w L Y < k*h-h/4) → Y ∈ allowed v a L b (k*h)

lemma range_tests (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hb : |b| < a) (hL : 0 < L) (hh : 0 < h) (hr : 10000 ≤ R)
    (hs : supportedAt v b ν) :
    ∃ F, RangeTests v a b L h R F := by
  let J := Finset.range ⌊R^4⌋₊
  let G := fun i : ℕ => levelPair v a b L h (i+1:ℕ)
  have hr' : 1 ≤ R := by linarith
  have h₀ : 1 ≤ R^4 := one_le_pow₀ hr'
  refine ⟨insert b (J.biUnion G),Finset.mem_insert_self _ _,?_,?_,?_⟩
  · have ht : (J.card:ℝ) ≤ R^4 := by
      simpa [J] using Nat.floor_le (zero_le_one.trans h₀)
    have hi := (Finset.card_insert_le b (J.biUnion G)).trans (Nat.add_le_add_right
      (Finset.card_biUnion_le_card_mul J G 2 (fun i _ =>
        (Finset.card_insert_le _ _).trans (by simp))) _)
    have h₁ : ((insert b (J.biUnion G)).card:ℝ) ≤ J.card*2+1 := by exact_mod_cast hi
    linarith
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact own_slope hv hf hb hL hh hr'
    obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp hw
    have hu : i+1 ≤ ⌊R^4⌋₊ := Finset.mem_range.mp hi
    have h₁ : ((i+1:ℕ):ℝ) ≤ R^4 :=
      (Nat.cast_le.mpr hu).trans (Nat.floor_le (zero_le_one.trans h₀))
    exact (level_pair hv hf hb hL hh hr hs (by simp) h₁).1 w hi'
  rintro (_|i) hk hi Y hy
  · omega
  have hj : i ∈ J := Finset.mem_range.mpr (Nat.le_floor hi)
  exact (level_pair hv hf hb hL hh hr hs (by simp) hi).2 Y fun w hw =>
    hy w (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i,hj,hw⟩))

end Chord

end TetrominoDeposition.Cell
