/-
Le Chen. One block as a local test. The event that the best path from the output
y to the input x over (s, t] earns z, with a search of depth at most k, is read from the word
of launches in the box of radius 4(k + 1) about y. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SpatialWords
public import TetrominoDeposition.Cell.LocalTests
public import TetrominoDeposition.Cell.Tilt

@[expose] public section
noncomputable section

open Function Set MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical SpatialTest Competition

namespace Return

/-- The best path from the output y at time t to the input x at time s earns z,
and the search from y has depth at most k. -/
def Hit (n : Counts) (M : Bits) (s t : Time) (y x : ℤ) (z k : ℕ) : Prop :=
  passage n (marks M) s t x y = ((z:ℤ) : WithBot ℤ) ∧ ¬ chain n s (k+1) y (Ioc s t)

/-- Zero at x and too low elsewhere for a path of small depth to gain from it. -/
def peak (x : ℤ) (k : ℕ) : Profile ℝ := fun i => if i = x then 0 else -(4*(k:ℝ)+1)

/-- The sites read by a search of depth at most k from y. -/
def sitesOf (y : ℤ) (k : ℕ) : Finset ℤ := Finset.Icc (y - 4*((k+1:ℕ):ℤ)) (y + 4*((k+1:ℕ):ℤ))

/-- The condition on the word of the box. -/
def blockWord (y x : ℤ) (z k : ℕ) (W : List Letter) : Prop :=
  W.foldr readRow (peak x k) y = z ∧ ¬ deep (k+1) y W

/-- The box of a block. -/
def blockBox (s t : Time) (y : ℤ) (k : ℕ) : Tag → Set Time :=
  fun p => {v | p.1 ∈ sitesOf y k ∧ v ∈ Ioc s t}

/-- The block as a set of clock fields. -/
def blockTest (s t : Time) (y x : ℤ) (z k : ℕ) : Set ClockField :=
  {φ | blockWord y x z k (boxLetters s t (sitesOf y k) (region (blockBox s t y k) φ))}

lemma blockTest_local (s t : Time) (y x : ℤ) (z k : ℕ) :
    IsLocal (blockBox s t y k) (blockTest s t y x z k) :=
  words_local _ s t (sitesOf y k) s t (sitesOf y k) fun W _ => blockWord y x z k W

variable {n : Counts} {M : Bits} {s t : Time} {x y q : ℤ} {z k : ℕ}

/-- Rewards at small depth. -/
lemma reward_le (hn : good n) (hst : s ≤ t) (hk : ¬ chain n s (k+1) y (Ioc s t))
    (hq : passage n (marks M) s t x y = (q : WithBot ℤ)) : q ≤ 4*(k:ℤ) := by
  obtain ⟨-,mx,bd⟩ := path_formula hn (marks M) s t hst y
  obtain ⟨cs,hr⟩ := ((passage_coe hn hst).1 hq).1
  have a := (mx 0).2 (mem_image_of_mem _ (show (cs,x,q) ∈ routes n (marks M) s t y from hr))
  have c := bd k hk
  simp only [Pi.zero_apply, Nat.cast_zero, zero_add] at a
  omega

/-- The flow from the peak decides the event. -/
lemma hit_flow (hn : good n) (hst : s ≤ t) (hk : ¬ chain n s (k+1) y (Ioc s t)) :
    flow realStep n (marks M) s (peak x k) t y = z ↔
      passage n (marks M) s t x y = ((z:ℤ) : WithBot ℤ) := by
  obtain ⟨x',q,hq,hf⟩ := winner hn hst (marks M) (peak x k) y
  have hq4 := reward_le hn hst hk hq
  have hq4' : (q:ℝ) ≤ 4*(k:ℝ) := by exact_mod_cast hq4
  constructor
  · intro h
    rw [h] at hf
    by_cases hx : x' = x
    · subst hx
      simp only [peak, ite_true, zero_add] at hf
      have e : (z:ℤ) = q := by exact_mod_cast hf
      rw [hq, e]
    · simp only [peak, hx, ite_false] at hf
      have hz : (0:ℝ) ≤ z := Nat.cast_nonneg z
      linarith
  · intro h
    have a := score_le hn hst (peak x k) h
    simp only [peak, ite_true, zero_add, Int.cast_natCast] at a
    by_cases hx : x' = x
    · subst hx
      rw [hq] at h
      have e : q = (z:ℤ) := WithBot.coe_inj.1 h
      rw [hf, e]
      simp [peak]
    · have hz : (0:ℝ) ≤ z := Nat.cast_nonneg z
      change (z:ℝ) ≤ _ at a
      rw [hf] at a
      simp only [peak, hx, ite_false] at a
      linarith

/-- On good clocks the test is the event. -/
theorem blockTest_iff (hn : good n) (hst : s ≤ t) :
    fieldOf n M ∈ blockTest s t y x z k ↔ Hit n M s t y x z k := by
  obtain ⟨L,hL,-⟩ := schedule_exists hn.1 s t (sitesOf y k)
  have hr : boxLetters s t (sitesOf y k) (region (blockBox s t y k) (fieldOf n M)) =
      Competition.letters M L := word_read hn.1 M hst (fun _ hp _ hv => ⟨hp,hv⟩) hL
  change blockWord y x z k (boxLetters s t (sitesOf y k) _) ↔ _
  rw [hr, blockWord, ← depth_word (k := k+1) hn.1 M hL subset_rfl, Hit]
  refine and_congr_left fun hk => ?_
  rw [← flow_word (k := k+1) hn hst M hL subset_rfl hk (peak x k)]
  exact hit_flow hn hst hk

end Return

end TetrominoDeposition.Cell
