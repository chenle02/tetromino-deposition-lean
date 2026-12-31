/-
Le Chen. Positive excess, diagonal deficit and simultaneous connections. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.Target
public import TetrominoDeposition.Ring.Incoming
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.Passages

variable {L : ℕ} [NeZero L] {w : List (Letter L)} {h E : ℝ} {x y : ZMod L} {k : ℤ}

/-- A missing pair contributes zero only to the upper excess. -/
private def entry (h : ℝ) (r : WithBot ℤ) : ℝ :=
  WithBot.recBotCoe (motive := fun _ => ℝ) 0 (fun n : ℤ => max ((n:ℝ) - h) 0) r

lemma excess_at (hk : passage w y x = ↑k) (h : ℝ) :
    max ((k:ℝ) - h) 0 ≤ excess w h := by
  have he : entry h (passage w y x) ≤ excess w h :=
    (le_peak (fun j => entry h (passage w j x)) y).trans
      (le_peak (fun i => peak fun j => entry h (passage w j i)) x)
  rw [hk] at he
  exact he

lemma diagonal (w : List (Letter L)) (x : ZMod L) :
    ∃ k : ℤ, passage w x x = ↑k ∧ k ∈ weightsAt w x x :=
  optimal_weight (ne_bot_of_gt ((WithBot.bot_lt_coe (0:ℤ)).trans_le (passage_stay w x)))

lemma deficit_at (hk : passage w x x = ↑k) (h : ℝ) :
    max (h - (k:ℝ)) 0 ≤ deficit w h := by
  have he : max (h - (((passage w x x).unbotD 0 : ℤ) : ℝ)) 0 ≤ deficit w h :=
    le_peak (fun i => max (h - (((passage w i i).unbotD 0 : ℤ) : ℝ)) 0) x
  rw [hk,WithBot.unbotD_coe] at he
  exact he

lemma excess_nonneg (w : List (Letter L)) (h : ℝ) : 0 ≤ excess w h := by
  obtain ⟨_,hk,_⟩ := diagonal w 0
  exact (le_max_right _ _).trans (excess_at hk h)

lemma deficit_nonneg (w : List (Letter L)) (h : ℝ) : 0 ≤ deficit w h := by
  obtain ⟨_,hk,_⟩ := diagonal w 0
  exact (le_max_right _ _).trans (deficit_at hk h)

lemma cost_nonneg (w : List (Letter L)) (h : ℝ) : 0 ≤ cost w h :=
  add_nonneg (excess_nonneg w h) (deficit_nonneg w h)

lemma excess_le (hE : 0 ≤ E)
    (hu : ∀ x y, ∀ k : ℤ, passage w y x = ↑k → (k:ℝ) - h ≤ E) :
    excess w h ≤ E := by
  change peak (fun i => peak fun j => entry h (passage w j i)) ≤ E
  refine Finset.sup'_le _ _ fun x _ => Finset.sup'_le _ _ fun y _ => ?_
  change entry h (passage w y x) ≤ E
  by_cases hb : passage w y x = ⊥
  · rw [hb]
    exact hE
  obtain ⟨k,hk,_⟩ := optimal_weight hb
  rw [hk]
  exact max_le (hu x y k hk) hE

lemma deficit_le (hE : 0 ≤ E)
    (hd : ∀ x, ∃ k ∈ weightsAt w x x, h-E ≤ (k:ℝ)) : deficit w h ≤ E := by
  unfold deficit
  refine Finset.sup'_le _ _ fun x _ => ?_
  change max (h - (((passage w x x).unbotD 0 : ℤ) : ℝ)) 0 ≤ E
  obtain ⟨r,hr,hl⟩ := hd x
  obtain ⟨k,hk,_⟩ := diagonal w x
  have hle : (r:ℝ) ≤ k := by exact_mod_cast ((passage_coe_iff w x x k).mp hk).2 hr
  rw [hk,WithBot.unbotD_coe]
  exact max_le (by linarith only [hl,hle]) hE

lemma deficit_le_stay (w : List (Letter L)) (h : ℝ) : deficit w h ≤ max h 0 := by
  refine deficit_le (le_max_right _ _) fun x => ?_
  obtain ⟨k,hk,hm⟩ := diagonal w x
  have hs := passage_stay w x
  rw [hk,← WithBot.coe_zero,WithBot.coe_le_coe] at hs
  exact ⟨k,hm,(sub_nonpos.mpr (le_max_left h 0)).trans (Int.cast_nonneg hs)⟩

/-- The lower witness guarantees existence even if the lower threshold is negative. -/
lemma allPairs_of_bounds (hl : ∀ x y, ∃ k ∈ weightsAt w y x, h-E ≤ (k:ℝ))
    (hu : excess w h ≤ E) : allPairs w h E := by
  intro x y
  obtain ⟨r,hr,hlo⟩ := hl x y
  obtain ⟨k,hk,_⟩ := optimal_weight
    (ne_bot_of_gt ((WithBot.bot_lt_coe r).trans_le (best_weight hr)))
  have hle : (r:ℝ) ≤ k := by exact_mod_cast ((passage_coe_iff w y x k).mp hk).2 hr
  exact ⟨k,hk,abs_le.mpr ⟨by linarith only [hlo,hle],
    (le_max_left _ _).trans ((excess_at hk h).trans hu)⟩⟩

end TetrominoDeposition.Ring.Passages
