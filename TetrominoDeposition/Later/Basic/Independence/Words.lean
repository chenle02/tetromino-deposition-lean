/- Le Chen. T:independence. Hits, empty sites, and a strict deletion witness. -/
module

public import TetrominoDeposition.Later.Basic.Target
public import TetrominoDeposition.Ring.GainBounds
public import TetrominoDeposition.Ring.TrialBlocks

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal
namespace TetrominoDeposition.Later.Basic.Columns

open Graphical _root_.TetrominoDeposition.Ring

open scoped Classical

variable {L : ℕ} {g : Mark} {w : List (Letter L)}

def hits (x : ZMod L) : Set (Letter L) :=
  {a | ∃ j ∈ footprint a.2, a.1 + j = x}

def clear (D : Set (Letter L)) (w : List (Letter L)) : Prop :=
  ∀ a ∈ w, a ∉ D

def trim (D : Set (Letter L)) (w : List (Letter L)) :=
  w.filter fun a => decide (a ∉ D)

lemma trim_snoc (D : Set (Letter L)) (w : List (Letter L)) (a : Letter L) :
    trim D (w ++ [a]) = if a ∈ D then trim D w else trim D w ++ [a] := by
  by_cases ha : a ∈ D <;> simp [trim, ha]

lemma clear_snoc (D : Set (Letter L)) (w : List (Letter L)) (a : Letter L) :
    clear D (w ++ [a]) ↔ clear D w ∧ a ∉ D := by
  simp only [clear, List.forall_mem_append, List.forall_mem_singleton]

lemma hit_self (x : ZMod L) (g : Mark) : (x,g) ∈ hits x :=
  ⟨0, Cell.anchor_hit g, by simp⟩

lemma next_misses (x : ZMod L) (hw : Landing.width g < L) : (x+1,g) ∉ hits x := by
  rintro ⟨j,hj,e⟩
  obtain ⟨hj₀,hj'⟩ := Landing.footprint_width (g := g) hj
  have eq : x + ((1 + j : ℤ) : ZMod L) = x + ((0 : ℤ) : ZMod L) := by
    simpa only [Int.cast_add, Int.cast_one, Int.cast_zero, add_zero, ← add_assoc] using e
  have := Landing.offset_cast_inj (by omega) le_rfl (by omega) (by omega) (add_left_cancel eq)
  omega

lemma hit_gain {a : Letter L} (ha : Landing.width a.2 < L) (f : Surface L)
    {x : ZMod L} (hx : a ∈ hits x) : f x + 1 ≤ launch f a x := by
  obtain ⟨j,hj,rfl⟩ := hx
  obtain ⟨hr,hw,_⟩ := step_bounds _ _ hj
  rw [on_foot ha hj]
  exact (add_le_add le_rfl (show (1 : ℝ) ≤ weight a.2 j j by exact_mod_cast hw)).trans
    ((Cell.real_row hj (fun c => f (a.1+c))).2 (mem_image_of_mem _ hr))

lemma zero_iff (x : ZMod L) (hw : Fits w) :
    run w 0 x = 0 ↔ clear (hits x) w := by
  induction w using List.reverseRecOn with
  | nil => simp [run, clear]
  | append_singleton w a ih =>
    obtain ⟨h,h'⟩ := fits_snoc hw
    rw [run_snoc, clear_snoc, ← ih h]
    by_cases hx : a ∈ hits x
    · have hp : 0 < launch (run w 0) a x :=
        lt_of_lt_of_le (add_pos_of_nonneg_of_pos (run_grows h 0 x) one_pos) (hit_gain h' _ hx)
      simp [hp.ne', hx]
    · rw [off_foot _ _ _ (fun j hj e => hx ⟨j,hj,e⟩)]
      simp [hx]

lemma not_all_zero (hw : Fits w) (hne : w ≠ []) : ¬ ∀ x, run w 0 x = 0 := by
  intro h
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil w hne
  exact (zero_iff a.1 hw).mp (h a.1) a ha (hit_self _ _)

lemma trim_le (D : Set (Letter L)) (hw : Fits w) :
    run (trim D w) 0 ≤ run w 0 := by
  induction w using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton w a ih =>
    obtain ⟨h,h'⟩ := fits_snoc hw
    rw [trim_snoc, run_snoc]
    split
    · exact (ih h).trans (launch_grows h' _)
    · rw [run_snoc]
      intro x
      have hc := run_compare (w := [a]) (by simpa [Fits] using h') (run (trim D w) 0) (run w 0) 0
        (fun y => by rw [add_zero]; exact ih h y) x
      rw [add_zero] at hc
      exact hc

/-- Five arrivals at the right site, followed by one at the left.
Every interacting piece can read the right site at offset one. -/
lemma strict_word (x : ZMod L) (hg : Cell.interacting g) (hw : Landing.width g < L) :
    ∃ w : List (Letter L), (∀ a ∈ w, a.2 = g) ∧
      4 < run w 0 x ∧ run (trim (hits (x+1)) w) 0 x ≤ 4 := by
  let u := fun n => List.replicate n (x+1,g)
  let a : Letter L := (x,g)
  have gain (n : ℕ) : (n : ℝ) ≤ run (u n) 0 (x+1) := by
    induction n with
    | zero => simp [u, run]
    | succ n ih =>
      rw [show u (n+1) = u n ++ [(x+1,g)] from List.replicate_succ', run_snoc, Nat.cast_succ]
      exact (add_le_add ih le_rfl).trans (anchor_gain (a := (x+1,g)) hw _)
  have gone (n : ℕ) : trim (hits (x+1)) (u n) = [] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show u (n+1) = u n ++ [(x+1,g)] from List.replicate_succ', trim_snoc,
        ite_eq_left (hit_self _ _), ih]
  refine ⟨u 5 ++ [a], ?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with h|h
    · have := (List.mem_replicate.mp h).2
      rw [this]
    · rw [List.mem_singleton.mp h]
  · rw [run_snoc]
    exact lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (4 : ℝ) < (↑(5 : ℕ) : ℝ)) (gain 5))
      (anchor_nondec hg hw _ _)
  · rw [trim_snoc, gone]
    split
    · simp [run]
    · simpa only [List.nil_append, List.length_singleton, Nat.cast_one, mul_one] using
        run_bound (w := [a]) (by simpa [Fits, a] using hw) x

end TetrominoDeposition.Later.Basic.Columns
