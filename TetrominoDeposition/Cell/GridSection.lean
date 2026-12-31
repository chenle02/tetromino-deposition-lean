/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.GridWitness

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

variable {X₁ Y₁ : ℕ → ℤ}

lemma grid_attained (hf : readyFilm f) (s : Time) (j : ℕ) (w : ℝ) :
    ∃ X Y, optimalPieces (frames f) f.val.2 w (gridTime s j) s j X Y := by
  let T := gridTime s j
  obtain ⟨x,hx⟩ := cross_start hf T w
  obtain ⟨q,hq,hp⟩ := (cross_early hf).mp hx
  obtain ⟨k,hk,cs,h⟩ := optimal_weight (s:=0) hf.1 bot_le
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hq))
  rw [hk,WithBot.coe_le_coe] at hq
  have he : piecePay w x 0 k ≤ filmScore T w f :=
    cross_score hf ((cross_early hf).mpr ⟨k,hk.ge,rfl⟩)
  have hl : filmScore T w f ≤ piecePay w x 0 k := by
    rw [hp]
    exact add_le_add_left (Int.cast_le.mpr hq) _
  obtain ⟨X,Y,hX,hY,hZ⟩ := grid_witness (f:=f) (s:=s) (j:=j)
    (x:=x) (y:=0) (k:=k) ⟨cs,h⟩ w
  exact ⟨X,Y,hX,hY,hZ.trans (he.antisymm hl)⟩

lemma grid_section (hf : readyFilm f) (h : followsGrid f s j X₁ Y₁) (w : ℝ)
    {m : ℕ} (hi : i ≤ m) (hj : m ≤ j) :
    leg (frames f) f.val.2 (gridTime s i) (gridTime s m) (X₁ i) (X₁ m) w
      (gridPaySum w X₁ Y₁ m-gridPaySum w X₁ Y₁ i) := by
  induction m, hi using Nat.le_induction with
  | base => rw [sub_self]; exact leg.stay hf.1 le_rfl
  | succ m hm ih =>
    have ht : gridTime s i ≤ gridTime s m := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hm) (show 0 ≤ s from bot_le)
    have hu : gridTime s m ≤ gridTime s (m+1) := by rw [grid_succ]; exact le_self_add
    have he : gridPaySum w X₁ Y₁ (m+1)-gridPaySum w X₁ Y₁ i =
        gridPaySum w X₁ Y₁ m-gridPaySum w X₁ Y₁ i+
          piecePay w (X₁ m) (X₁ (m+1)) (Y₁ m) := by
      rw [gridPaySum,Finset.sum_range_succ]
      unfold gridPaySum
      ring
    rw [he]
    exact leg.join hf.1 ht hu (ih (by omega))
      ⟨Y₁ m,best_weight hf.1 hu (h m hj),rfl⟩

end Chord

end TetrominoDeposition.Cell
