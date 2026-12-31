/-
Le Chen. L:word-projection, choosing a site from the deleted interval. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.WordProjectionTarget
public import TetrominoDeposition.Ring.Dynamics
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Test

open Graphical TetrominoDeposition.Ring

variable {L : ℕ}

def turn (z : ZMod L) (a : Letter L) : Letter L := (a.1 + z, a.2)

/-- Fix an incoming site attaining the row maximum. An unchanged row
uses the site itself, including the fallback in the definition of pick. -/
private lemma launch_site (a : Letter L) (f : Surface L) (x : ZMod L) :
    ∃ y : ZMod L, ∀ g : Surface L, launch f a x + (g y - f y) ≤ launch g a x := by
  by_cases h : ∃ j, uniqueAt (fun i : ℤ => i ∈ footprint a.2 ∧ a.1 + i = x) j
  · obtain ⟨j,hj⟩ := h
    have hfoot : j ∈ footprint a.2 := hj.1.1
    obtain ⟨c,hc,he⟩ := (Cell.real_row hfoot (fun i => f (a.1+i))).1
    refine ⟨a.1+c, fun g => ?_⟩
    rw [launch, launch, pick_eq _ _ hj, pick_eq _ _ hj, ← he]
    refine le_trans ?_ ((Cell.real_row hfoot (fun i => g (a.1+i))).2
      (Set.mem_image_of_mem _ hc))
    change f (a.1+c) + (weight a.2 j c : ℝ) + (g (a.1+c) - f (a.1+c)) ≤
      g (a.1+c) + (weight a.2 j c : ℝ)
    linarith
  · refine ⟨x, fun g => ?_⟩
    simp only [launch, pick, dite_eq_right h]
    linarith

/-- The input site is chosen before the alternative profile is supplied. -/
lemma suffix_site (v : List (Letter L)) (f : Surface L) (x : ZMod L) :
    ∃ z : ZMod L, ∀ g : Surface L, run v f x + (g z - f z) ≤ run v g x := by
  induction v using List.reverseRecOn generalizing x with
  | nil =>
    refine ⟨x, fun g => ?_⟩
    change f x + (g x - f x) ≤ g x
    linarith
  | append_singleton v a ih =>
    obtain ⟨y,hy⟩ := launch_site a (run v f) x
    obtain ⟨z,hz⟩ := ih y
    refine ⟨z, fun g => ?_⟩
    rw [run_snoc, run_snoc]
    linarith only [hy (run v g), hz g]

private lemma rotate_turn (w : List (Letter L)) (z : ZMod L) (g : Surface L) :
    rotate z (run (w.map (turn z)) g) = run w (rotate z g) := by
  induction w generalizing g with
  | nil => rfl
  | cons a w ih =>
    change rotate z (run (w.map (turn z)) (launch g (turn z a))) =
      run w (launch (rotate z g) a)
    rw [ih]
    apply congrArg (run w)
    funext x
    have he (b d : ZMod L) : b + z = d + z ↔ b = d :=
      ⟨add_right_cancel, fun e => by rw [e]⟩
    simp only [rotate, launch, turn, add_right_comm a.1 z, he]

lemma run_turn (w : List (Letter L)) (z : ZMod L) (g : Surface L) (x : ZMod L) :
    run (w.map (turn z)) g x = run w (rotate z g) (x-z) := by
  simpa only [rotate, sub_add_cancel] using congrFun (rotate_turn w z g) (x-z)

private lemma unchanged {w : List (Letter L)} {S : Finset (ZMod L)}
    (writes : ∀ a ∈ w, ∀ j ∈ footprint a.2, a.1 + j ∈ S)
    (g : Surface L) {x : ZMod L} (hx : x ∉ S) : run w g x = g x := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    have ho : ∀ j ∈ footprint a.2, a.1 + j ≠ x := by
      intro j hj he
      exact hx (he ▸ writes a (by simp) j hj)
    rw [run_snoc, off_foot _ _ _ ho]
    exact ih (fun b hb => writes b (List.mem_append_left _ hb))

variable {fast slow : List (Letter L)} {S P : Finset (ZMod L)}

private lemma translate_order (hw : WordPair fast slow S P) (z : ZMod L) (g : Surface L) :
    let A := run (fast.map (turn z)) g
    let B := run (slow.map (turn z)) g
    g ≤ B ∧ B ≤ A ∧ B z + 1 ≤ A z ∧ ∀ x, g x < B x → B x + 1 ≤ A x := by
  obtain ⟨_,_,_,h0,writes,_,_,order⟩ := hw
  obtain ⟨hl,hm,hr⟩ := order (rotate z g)
  refine ⟨fun x => ?_, fun x => ?_, ?_, fun x hx => ?_⟩
  · rw [run_turn]
    simpa only [rotate, sub_add_cancel] using hl (x-z)
  · rw [run_turn, run_turn]
    exact hm (x-z)
  · rw [run_turn, run_turn, sub_self]
    exact hr 0 h0
  · rw [run_turn] at hx
    rw [run_turn, run_turn]
    apply hr
    by_contra hn
    rw [unchanged writes _ hn] at hx
    simp [rotate] at hx

lemma dominates (hw : WordPair fast slow S P) (v : List (Letter L)) (z : ZMod L)
    (g : Surface L) :
    run v (run (slow.map (turn z)) g) 0 ≤ run v (run (fast.map (turn z)) g) 0 := by
  obtain ⟨y,hy⟩ := suffix_site v (run (slow.map (turn z)) g) 0
  linarith only [hy (run (fast.map (turn z)) g), (translate_order hw z g).2.1 y]

/-- The chosen site gives the unit gain when deleting the retained launches
has zero effect. In general the loss is at most their effect on the output. -/
lemma witness (hw : WordPair fast slow S P) (f : Surface L) (v : List (Letter L)) :
    ∃ z : ZMod L, ∀ g : Surface L, f ≤ g →
      run v f 0 + 1 ≤ run v (run (fast.map (turn z)) g) 0 +
        (run v g 0 - run v (run (slow.map (turn z)) g) 0) := by
  obtain ⟨z,hz⟩ := suffix_site v f 0
  refine ⟨z, fun g hfg => ?_⟩
  let A := run (fast.map (turn z)) g
  let B := run (slow.map (turn z)) g
  change run v f 0 + 1 ≤ run v A 0 + (run v g 0 - run v B 0)
  obtain ⟨hl,_,h0,hr⟩ := translate_order hw z g
  by_cases h : run v B 0 ≤ run v g 0
  · have hA : f z + 1 ≤ A z := (add_le_add ((hfg z).trans (hl z)) le_rfl).trans h0
    linarith only [hz A, hA, h]
  · obtain ⟨y,hy⟩ := suffix_site v B 0
    have hu : g y < B y := by linarith only [hy g, h]
    have hA : B y + 1 ≤ A y := hr y hu
    linarith only [hy A, hA, hz g, hfg z]

end TetrominoDeposition.FiniteRing.Test
