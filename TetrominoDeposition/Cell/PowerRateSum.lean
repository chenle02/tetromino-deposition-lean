/-
Le Chen. Two regular families of counts with no common launch time: their sum is regular, and
its launches are the launches of the two. For the field with added launches. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.IncrementInserted

@[expose] public section
noncomputable section

open Function Set Filter Topology
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n m : Counts} {v : Time} {j : ℤ}

lemma sum_left (hn : regular n) (hm : regular m) (j : ℤ) (hv : 0 < v) :
    leftLim (fun t => n j t + m j t) v = leftLim (n j) v + leftLim (m j) v := by
  have := nhdsLT_neBot_of_exists_lt ⟨0, hv⟩
  exact leftLim_eq_of_tendsto (((hn j).2.1.tendsto_leftLim v).add ((hm j).2.1.tendsto_leftLim v))

lemma sum_ring (hn : regular n) (hm : regular m) :
    ring (fun j t => n j t + m j t) j v ↔ ring n j v ∨ ring m j v := by
  unfold ring
  by_cases hv : 0 < v
  · rw [sum_left hn hm j hv]
    simp only [hv, true_and]
    have h1 := (hn j).2.1.leftLim_le (le_refl v)
    have h2 := (hm j).2.1.leftLim_le (le_refl v)
    omega
  · simp [hv]

/-- The sum of two regular families with no common launch time is regular. -/
lemma sum_regular (hn : regular n) (hm : regular m) (hc : ∀ j l t, ring n j t → ¬ ring m l t) :
    regular (fun j t => n j t + m j t) := by
  intro j
  obtain ⟨a0, am, ac, af, aj⟩ := hn j
  obtain ⟨b0, bm, bc, bf, bj⟩ := hm j
  refine ⟨by simp [a0, b0], fun s t hst => add_le_add (am hst) (bm hst), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t
    exact (ac.isRightContinuous t).tendsto.add (bc.isRightContinuous t).tendsto
  · intro t
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨0, by simp⟩
    · exact ⟨_, (am.tendsto_leftLim t).add (bm.tendsto_leftLim t)⟩
  · intro T
    refine ((af T).union (bf T)).subset ?_
    rintro t ⟨ht, hr⟩
    rcases (sum_ring hn hm).mp hr with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  · intro t hr
    have hv := hr.1
    rcases (sum_ring hn hm).mp hr with h | h
    · obtain ⟨h1, h2⟩ := aj t h
      have still : ∀ l, leftLim (m l) t = m l t := fun l => still_left hm hv (hc j l t h)
      constructor
      · rw [sum_left hn hm j hv]
        show n j t + m j t = _
        have := still j
        omega
      · intro l hl
        rw [sum_left hn hm l hv]
        show n l t + m l t = _
        have := still l
        have := h2 l hl
        omega
    · obtain ⟨h1, h2⟩ := bj t h
      have still : ∀ l, leftLim (n l) t = n l t := fun l =>
        still_left hn hv fun hl => hc l j t hl h
      constructor
      · rw [sum_left hn hm j hv]
        show n j t + m j t = _
        have := still j
        omega
      · intro l hl
        rw [sum_left hn hm l hv]
        show n l t + m l t = _
        have := still l
        have := h2 l hl
        omega

/-! ### Regularity from the paths -/

/-- A nondecreasing count has finitely many jumps before any time. -/
lemma jumps_finite {f : Time → ℕ} (hf : Monotone f) (T : Time) :
    {t | t ≤ T ∧ 0 < t ∧ leftLim f t < f t}.Finite := by
  have key : ∀ S : Finset Time, (∀ t ∈ S, leftLim f t < f t) →
      ∀ b, (∀ t ∈ S, t < b) → S.card ≤ leftLim f b := by
    intro S
    induction S using Finset.induction_on_max with
    | empty => intro _ b _; simp
    | insert a S ha ih =>
      intro hS b hb
      have h1 := ih (fun t ht => hS t (Finset.mem_insert_of_mem ht)) a ha
      have h2 := hS a (Finset.mem_insert_self a S)
      have h3 := hf.le_leftLim (hb a (Finset.mem_insert_self a S))
      rw [Finset.card_insert_of_notMem fun h => lt_irrefl a (ha a h)]
      omega
  by_contra hinf
  obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (f (T + 1) + 1)
  have h1 := key S (fun t ht => (hS ht).2.2) (T + 1)
    (fun t ht => lt_of_le_of_lt (hS ht).1 (lt_add_one T))
  have h2 := hf.leftLim_le (le_refl (T + 1))
  omega

/-- Counts that start at zero, are nondecreasing and right-continuous, jump by
one, and never jump at two sites at once, are regular. -/
lemma regular_of (h0 : ∀ i, m i 0 = 0) (hm : ∀ i, Monotone (m i))
    (hc : ∀ i, IsRightContinuous (m i))
    (unit : ∀ i t, m i t ≤ leftLim (m i) t + 1)
    (nt : ∀ i l t, l ≠ i → ring m i t → ¬ ring m l t) : regular m := by
  intro i
  refine ⟨h0 i, hm i, ⟨hc i, ?_⟩, ?_, ?_⟩
  · intro t
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨0, by simp⟩
    · exact ⟨_, (hm i).tendsto_leftLim t⟩
  · intro T
    exact (jumps_finite (hm i) T).subset fun t ht => ⟨ht.1, ht.2.1, ht.2.2⟩
  · intro t hr
    refine ⟨le_antisymm (unit i t) hr.2, fun l hl => ?_⟩
    exact le_antisymm (not_lt.mp fun h => nt i l t hl hr ⟨hr.1, h⟩) ((hm l).leftLim_le le_rfl)

end TetrominoDeposition.Cell
