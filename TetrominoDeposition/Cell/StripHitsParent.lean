/-
Le Chen. Expected visits and hits under the parent flags. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripHitsEvents
public import TetrominoDeposition.Cell.StripHitsSelect

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord

namespace StripHits

variable {Ω : Type*} {n : ℕ}

def hits (U F : Set Ω) (K : ℕ) (E M : Fin n → ℤ → Set Ω) (ω : Ω) :=
  ∑ i, tick (U ∩ F ∩ stripHit K (E i) (M i)) ω

def flagged (F : Set Ω) (M : Fin n → ℤ → Set Ω) (K L : ℕ) :=
  F.indicator (fun ω => (markLength M K L ω:ℝ))

lemma flagged_nonneg (F : Set Ω) (M : Fin n → ℤ → Set Ω) (K L : ℕ) (ω : Ω) :
    0 ≤ flagged F M K L ω :=
  indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _

lemma light (U F : Set Ω) (K : ℕ) {L : ℕ} {E : Fin n → ℤ → Set Ω}
    (M : Fin n → ℤ → Set Ω) {ω : Ω} (h : fits E ω L) :
    hits U F K E M ω ≤ flagged F M K L ω := by
  classical
  unfold hits flagged
  by_cases hf : ω ∈ F
  · rw [indicator_of_mem hf, tick_sum _ (fun i => U ∩ F ∩ stripHit K (E i) (M i))]
    exact Nat.cast_le.mpr (selected _ (fun _ hi => (Finset.mem_filter.mp hi).2.2) h)
  · rw [indicator_of_notMem hf,zero_beyond (fun i => stripHit K (E i) (M i)) _
      (show ω ∉ U ∩ F from fun h' => hf h'.2)]

lemma parent (U F : Set Ω) (K : ℕ) {E : Fin n → ℤ → Set Ω}
    (M : Fin n → ℤ → Set Ω) {ω : Ω} {A : ℝ} (hA : 1 ≤ A)
    {ℓ : Fin n → ℕ} (h : fits E ω (2 * ∑ i, ℓ i)) :
    let L := ⌊2*(n:ℝ)*A^100⌋₊
    A^100 * (hits U F K E M ω - flagged F M K L ω) ≤ ∑ i, (ℓ i:ℝ) := by
  classical
  intro L
  have ha : 0 ≤ A^100 := pow_nonneg (by linarith) _
  by_cases hb : (∑ i, (ℓ i:ℝ)) ≤ n*A^100
  · have ht : 2 * ∑ i, ℓ i ≤ L := by
      apply Nat.le_floor
      push_cast
      linarith
    have hf : fits E ω L := fun j f h' x hx => (h j f h' x hx).trans ht
    exact (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr (light U F K M hf))).trans
      (by positivity)
  · have hn : hits U F K E M ω ≤ (n:ℝ) := by
      unfold hits
      rw [tick_sum _ (fun i => U ∩ F ∩ stripHit K (E i) (M i))]
      apply Nat.cast_le.mpr
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    calc
      _ ≤ A^100*n := mul_le_mul_of_nonneg_left
        ((sub_le_self _ (flagged_nonneg F M K L ω)).trans hn) ha
      _ ≤ _ := (mul_comm _ _).le.trans (le_of_not_ge hb)

end StripHits

end TetrominoDeposition.Cell
