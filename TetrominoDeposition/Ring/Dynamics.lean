module

public import TetrominoDeposition.Ring.Edge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} {a : Letter L} {w v : List (Letter L)}

lemma fits_snoc (hw : Fits (w ++ [a])) : Fits w ∧ Landing.width a.2 < L :=
  ⟨fun b hb => hw b (List.mem_append_left _ hb), hw a (by simp)⟩

lemma run_append (w v : List (Letter L)) (h : Surface L) :
    run (w ++ v) h = run v (run w h) := List.foldl_append

lemma run_snoc (w : List (Letter L)) (a : Letter L) (h : Surface L) :
    run (w ++ [a]) h = launch (run w h) a := run_append w [a] h

lemma launch_grows (ha : Landing.width a.2 < L) (h : Surface L) :
    h ≤ launch h a := by
  intro x
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨q,he,hq⟩ := stay_edge a x
  exact (le_add_of_nonneg_right (show (0 : ℝ) ≤ q by exact_mod_cast hq)).trans (he.le ha h)

lemma run_grows (hw : Fits w) (h : Surface L) : h ≤ run w h := by
  induction w using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton w a ih =>
    obtain ⟨h₁,h₂⟩ := fits_snoc hw
    rw [run_snoc]
    exact (ih h₁).trans (launch_grows h₂ _)

lemma run_bound (hw : Fits w) (x : ZMod L) : run w 0 x ≤ 4 * (w.length : ℝ) := by
  induction w using List.reverseRecOn generalizing x with
  | nil => simp [run]
  | append_singleton w a ih =>
    obtain ⟨h₁,h₂⟩ := fits_snoc hw
    obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨z,q,he,eq⟩ := best_edge h₂ (run w 0) x
    rw [run_snoc,eq,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one,
      mul_add,mul_one]
    exact add_le_add (ih h₁ _) (by exact_mod_cast he.reward)

lemma run_compare (hw : Fits w) (h k : Surface L) (d : ℝ)
    (hk : ∀ x, h x ≤ k x + d) (x : ZMod L) : run w h x ≤ run w k x + d := by
  induction w using List.reverseRecOn generalizing x with
  | nil => exact hk x
  | append_singleton w a ih =>
    obtain ⟨h₁,h₂⟩ := fits_snoc hw
    obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨z,q,he,eq⟩ := best_edge h₂ (run w h) x
    rw [run_snoc,run_snoc,eq]
    exact (add_le_add_left (ih h₁ z) _).trans
      ((add_right_comm _ d _).trans_le (add_le_add_left (he.le h₂ _) d))

lemma run_shift (hw : Fits w) (h : Surface L) (d : ℝ) :
    run w (fun x => h x + d) = fun x => run w h x + d := by
  funext x
  apply le_antisymm (run_compare hw _ _ d (fun _ => le_rfl) x)
  have hb := run_compare hw h (fun x => h x + d) (-d) (fun x => by simp) x
  rwa [← sub_eq_add_neg, le_sub_iff_add_le] at hb

lemma launch_rotate (ha : Landing.width a.2 < L) (d : ZMod L) (h : Surface L) :
    launch (rotate d h) (moveLetter d a) = rotate d (launch h a) := by
  funext x
  change _ = launch h a (x+d)
  have e (j : ℤ) : (moveLetter d a).1 + j + d = a.1 + j := by
    simp only [moveLetter, add_right_comm _ (j : ZMod L) d, sub_add_cancel]
  by_cases hit : ∃ j ∈ footprint (moveLetter d a).2, (moveLetter d a).1 + j = x
  · obtain ⟨j,hj,rfl⟩ := hit
    rw [e, on_foot (a := moveLetter d a) ha hj, on_foot (a:=a) ha hj]
    have hv : (fun c : ℤ => rotate d h ((moveLetter d a).1 + c)) =
        fun c : ℤ => h (a.1+c) := funext fun c => congrArg h (e c)
    rw [hv]
    rfl
  · push Not at hit
    rw [off_foot _ _ _ hit, off_foot]
    · rfl
    · intro j hj eq
      exact hit j hj (add_right_cancel ((e j).trans eq))

lemma run_rotate (hw : Fits w) (h : Surface L) (d : ZMod L) :
    run (w.map (moveLetter d)) (rotate d h) = rotate d (run w h) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    obtain ⟨h₁,h₂⟩ := fits_snoc hw
    rw [List.map_append,List.map_singleton,run_snoc,run_snoc,ih h₁,launch_rotate h₂]

end TetrominoDeposition.Ring
