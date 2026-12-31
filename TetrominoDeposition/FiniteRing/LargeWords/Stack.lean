/-
Le Chen. L:large-words, repeated launches at a single anchor. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.LargeWordsTarget
public import TetrominoDeposition.Ring.Rise
public import TetrominoDeposition.Landing.Offsets

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Large

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} {g : Mark}

/-- A reader can coincide with a footprint site only at its own offset.
This allows the two exterior readers to coincide with one another. -/
private lemma read_hit (hw : Landing.width g < L) {j c : ℤ} (hj : j ∈ footprint g)
    (hc : c ∈ readers g) (he : (j : ZMod L) = c) : j = c := by
  obtain ⟨hj₀, hjw⟩ := Landing.footprint_width hj
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub j c L).mp he
  have hlt : |c - j| < (L : ℤ) := by
    rw [abs_lt]
    rcases Landing.cost_source (Landing.cost_attained hc) with hp | ⟨_, i, r, hp, h, _, _⟩
    · obtain ⟨hc₀, hcw⟩ := Landing.footprint_width (Landing.in_foot g hp)
      omega
    · obtain ⟨hi₀, hiw⟩ := Landing.footprint_width (Landing.in_foot g hp)
      have := abs_le.mp h.le
      omega
  exact (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm

private lemma rise_exact (hg : Cell.interacting g) (hw : Landing.width g < L)
    {k : ℤ} (hk : k ∈ footprint g)
    (hm : ∀ j ∈ footprint g, (weight g j j : ℝ) ≤ weight g k k)
    (a : ZMod L) (f : Surface L) :
    level g a (launch f (a,g)) = level g a f + (weight g k k : ℝ) := by
  refine le_antisymm ?_ (repeat_gain hg hw a f hk)
  obtain ⟨c, hc, he⟩ := (level_max hg hw a (launch f (a,g))).1
  change launch f (a,g) (a+c) - (cost g c : ℝ) = _ at he
  rw [← he]
  by_cases hit : ∃ j ∈ footprint g, a + j = a + c
  · obtain ⟨j, hj, h⟩ := hit
    have hjc := read_hit hw hj hc (add_left_cancel h)
    subst j
    rw [covered_level hg hw a f hj, add_sub_assoc, ← weight_cap]
    exact add_le_add le_rfl (hm c hj)
  · push Not at hit
    rw [off_foot (a,g) f _ hit]
    have hb : (1 : ℝ) ≤ weight g k k := by exact_mod_cast (step_bounds g k hk).2.1
    exact ((level_max hg hw a f).2 (Set.mem_image_of_mem _ hc)).trans
      (le_add_of_nonneg_right (zero_le_one.trans hb))

lemma stack {L : ℕ} [NeZero L] {g : Mark} (hg : Cell.interacting g)
    (hw : Landing.width g < L) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ (a : ZMod L) (n : ℕ) (f : Surface L),
      (f a + 1 + n * b ≤ run (List.replicate (n+1) (a,g)) f a) ∧
      ∀ M : ℝ, (∀ j ∈ readers g, f (a+j) ≤ M) → ∀ j ∈ footprint g,
        run (List.replicate (n+1) (a,g)) f (a+j) ≤ M + 4 + n * b := by
  have hz : (0 : ℤ) ∈ footprint g := (Cell.catalogue_moves g hg).1.1
  obtain ⟨k, hk, hm⟩ := (footprint g).exists_max_image
    (fun j => (weight g j j : ℝ)) ⟨0, hz⟩
  refine ⟨weight g k k, by exact_mod_cast (step_bounds g k hk).2.1, ?_⟩
  intro a n f
  have hr : level g a (run (List.replicate n (a,g)) f) =
      level g a f + n * (weight g k k : ℝ) := by
    induction n with
    | zero => simp [run]
    | succ n ih =>
      rw [List.replicate_succ', run_snoc, rise_exact hg hw hk hm, ih,
        Nat.cast_succ, add_mul, one_mul, add_assoc]
  rw [List.replicate_succ', run_snoc, anchor_level, hr]
  constructor
  · have h := (level_max hg hw a f).2
      (Set.mem_image_of_mem _ (step_bounds g 0 hz).1)
    simp only [Int.cast_zero, add_zero] at h
    have hd : (1 : ℝ) ≤ weight g 0 0 := by exact_mod_cast (step_bounds g 0 hz).2.1
    rw [weight_cap] at hd
    linarith
  · intro M hM j hj
    rw [covered_level hg hw a _ hj, hr]
    obtain ⟨c, hc, he⟩ := (level_max hg hw a f).1
    change f (a+c) - (cost g c : ℝ) = level g a f at he
    have hu : (weight g j c : ℝ) ≤ 4 := by
      exact_mod_cast ((step_bounds g j hj).2.2 c hc).2.2
    rw [weight_cap] at hu
    linarith [hM c hc]

end TetrominoDeposition.FiniteRing.Large
