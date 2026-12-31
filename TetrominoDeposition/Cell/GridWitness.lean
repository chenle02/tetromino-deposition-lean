/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmSplit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

def gridPaySum (w : ℝ) (X Y : ℕ → ℤ) (j : ℕ) :=
  ∑ i ∈ Finset.range j, piecePay w (X i) (X (i+1)) (Y i)

def followsGrid (f : Film) (s : Time) (j : ℕ) (X Y : ℕ → ℤ) :=
  ∀ i < j, Y i ∈ weightsAt (frames f) f.val.2 (gridTime s i) (gridTime s (i+1))
    (X i) (X (i+1))

lemma grid_witness (hk : k ∈ weightsAt (frames f) f.val.2 0 (gridTime s j) x y) (w : ℝ) :
    ∃ X Y, X j = y ∧ followsGrid f s j X Y ∧ gridPaySum w X Y j = piecePay w x y k := by
  induction j generalizing y k with
  | zero =>
    obtain ⟨cs,h⟩ := hk
    have he : gridTime s 0 = 0 := by simp [gridTime]
    rw [he] at h
    cases h with
    | stop => exact ⟨fun _ => x,fun _ => 0,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim,
        by simp [gridPaySum,piecePay]⟩
    | step hu => exact ((not_lt.mpr hu.2) hu.1).elim
  | succ m ih =>
    obtain ⟨cs,h⟩ := hk
    have ht : gridTime s m ≤ gridTime s (m+1) := by rw [grid_succ]; exact le_self_add
    obtain ⟨z,l,r,a,b,hb,ha,_,rfl⟩ := cut_route bot_le ht h
    obtain ⟨X,Y,hX,hY,hZ⟩ := ih (y:=z) (k:=a) ⟨r,ha⟩
    let U := fun i => if i ≤ m then X i else y
    let V := fun i => if i < m then Y i else b
    refine ⟨U,V,by simp [U],?_,?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|h'
      · simpa only [U,V,ite_eq_left h',ite_eq_left h'.le,ite_eq_left (Nat.succ_le_of_lt h')] using hY i h'
      subst i
      simpa [U,V,hX] using (show b ∈ weightsAt (frames f) f.val.2 (gridTime s m)
        (gridTime s (m+1)) z y from ⟨l,hb⟩)
    have he : gridPaySum w U V m = gridPaySum w X Y m := by
      apply Finset.sum_congr rfl
      intro i hi
      have h' := Finset.mem_range.mp hi
      simp only [U,V,ite_eq_left h',ite_eq_left h'.le,ite_eq_left (Nat.succ_le_of_lt h')]
    rw [pay_add w x z,← hZ,← he]
    simp [gridPaySum,Finset.sum_range_succ,U,V,hX]

end Chord

end TetrominoDeposition.Cell
