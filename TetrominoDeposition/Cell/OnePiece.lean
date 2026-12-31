/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.LiftTranslation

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

lemma winner_reward (hf : readyFilm f) (T : Time) (w : ℝ) :
    ∃ x k, k ∈ weightsAt (frames f) f.val.2 0 T x 0 ∧
      piecePay w x 0 k = filmScore T w f := by
  obtain ⟨x,hx⟩ := cross_start hf T w
  obtain ⟨q,hq,hp⟩ := (cross_early hf).mp hx
  obtain ⟨k,hk,cs,h⟩ := optimal_weight (s:=0) hf.1 bot_le
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hq))
  rw [hk,WithBot.coe_le_coe] at hq
  refine ⟨x,k,⟨cs,h⟩,le_antisymm
    (cross_score hf ((cross_early hf).mpr ⟨k,hk.ge,rfl⟩)) ?_⟩
  rw [hp]
  exact add_le_add_left (Int.cast_le.mpr hq) _

lemma junction_position
    (hu : partitionControl (frames f) f.val.2 v a w ν C A R h D Z T T 1)
    (hk : k ∈ weightsAt (frames f) f.val.2 0 T x 0)
    (he : piecePay w x 0 k = filmScore T w f)
    (ht : t ≤ T) (hi : y ∈ weightsAt (frames f) f.val.2 0 t x z)
    (hj : k-y ∈ weightsAt (frames f) f.val.2 t T z 0) :
    |relativeSite T ν t z| ≤ R^4*Z := by
  let X := fun i : ℕ => if i = 0 then x else 0
  have ho : optimalPieces (frames f) f.val.2 w T T 1 X (fun _ => k) := by
    refine ⟨rfl,?_,?_⟩
    · intro i h'
      obtain rfl : i = 0 := by omega
      simpa [X] using hk
    · simpa [X,filmScore,tape,recordScore,frames] using he
  obtain ⟨_,_,hb⟩ := hu _ _ ho
  have h₁ := (hb 0 (by decide)).2.1
  simp only [Nat.cast_zero,zero_mul,zero_add,Nat.cast_one,one_mul] at h₁
  exact h₁ _ ⟨t,⟨bot_le,ht⟩,z,y,hi,k-y,hj,by omega,by simp⟩

end Chord

end TetrominoDeposition.Cell
