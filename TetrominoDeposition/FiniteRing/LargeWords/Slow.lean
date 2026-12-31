/-
Le Chen. L:large-words. Two stacks separated by an untouched column. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.LargeWords.Geometry
public import TetrominoDeposition.Ring.Dynamics

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Large

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} {g : Mark}

abbrev depth (g : Mark) : ℕ := 4 * Landing.width g + 5

def Writes (g : Mark) (u : List (Letter L)) : Prop :=
  ∀ p ∈ u, ∀ j ∈ footprint p.2, p.1 + j ∈ band L 0 (2 * w g)

lemma same {u : List (Letter L)} (hu : Writes g u) (f : Surface L) (x : ZMod L)
    (hx : x ∉ band L 0 (2 * w g)) : run u f x = f x := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton v a ih =>
    rw [run_snoc, off_foot]
    · exact ih (fun p hp => hu p (List.mem_append_left _ hp))
    · intro j hj he
      exact hx (he ▸ hu a (by simp) j hj)

private lemma off (a x : ZMod L) (f : Surface L) (n : ℕ)
    (hx : ∀ j ∈ footprint g, a + j ≠ x) :
    run (List.replicate n (a,g)) f x = f x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ',run_snoc,off_foot _ _ _ hx,ih]

/-- Even the exterior readers of the second stack miss the first.
The two integer representatives differ by a number in [1,L−1]. -/
private lemma gap (hl : 10 ≤ L) {c : ℤ} (hc : c ∈ readers g)
    {j : ℤ} (hj : j ∈ footprint g) :
    (0 : ZMod L) + j ≠ ((w g + 1 : ℤ) : ZMod L) + c := by
  have h₁ : -1 ≤ c ∧ c ≤ w g := Sign.readers_span g c hc
  have h₂ : 0 ≤ j ∧ j < w g := Sign.foot_span g j hj
  have h₃ := widths g
  rw [zero_add, ← Int.cast_add]
  intro e
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).mp e
  have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega)
  omega

lemma slow (hl : 10 ≤ L) {b : ℝ} (hb : 1 ≤ b)
    (hs : ∀ (a : ZMod L) (f : Surface L) (M : ℝ),
      (∀ j ∈ readers g, f (a+j) ≤ M) → ∀ j ∈ footprint g,
        run (List.replicate (depth g + 1) (a,g)) f (a+j) ≤ M + 4 + depth g * b) :
    ∃ u : List (Letter L), Local g u ∧ Writes g u ∧ u.length = 2*(depth g+1) ∧
      ∀ (f : Surface L) (M : ℝ), (∀ y ∈ band L (-1) (2*w g+1), f y ≤ M) →
      ∀ x ∈ band L 0 (2*w g), run u f x ≤ M + 4 + depth g * b := by
  let a : ZMod L := ((w g + 1 : ℤ) : ZMod L)
  let v := List.replicate (depth g + 1) ((0 : ZMod L),g)
  let t := List.replicate (depth g + 1) (a,g)
  have hw := widths g
  have hz : (0 : ZMod L) ∈ band L (-1) (2*w g) := by
    simpa only [Int.cast_zero] using (mem_band (L := L) (j := 0)
      (by decide : (-1:ℤ) ≤ 0) (by omega : (0:ℤ) ≤ 2*w g))
  have ha : a ∈ band L (-1) (2*w g) := mem_band (j := w g + 1) (by omega) (by omega)
  refine ⟨v ++ t,(Local.repeat hz).append (Local.repeat ha), ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp <;> rw [List.eq_of_mem_replicate hp] <;>
      intro j hj <;> have hj' : 0 ≤ j ∧ j < w g := Sign.foot_span g j hj
    · change (0 : ZMod L) + j ∈ _
      rw [zero_add]
      exact mem_band hj'.1 (by omega)
    · change ((w g+1 : ℤ) : ZMod L) + j ∈ _
      rw [← Int.cast_add]
      exact mem_band (by omega) (by omega)
  · simp only [v,t,List.length_append,List.length_replicate,two_mul]
  intro f M hm x hx
  rw [run_append]
  have ht : ∀ c ∈ readers g, run v f (a+c) ≤ M := by
    intro c hc
    have h₁ : -1 ≤ c ∧ c ≤ w g := Sign.readers_span g c hc
    rw [off (L := L) (g := g) 0 (a+(c:ZMod L)) f (depth g+1) (fun _ hj => gap hl hc hj)]
    apply hm
    unfold a
    rw [← Int.cast_add]
    exact mem_band (by omega) (by omega)
  by_cases h : ∃ j ∈ footprint g, a+j = x
  · obtain ⟨j,hj,rfl⟩ := h
    exact hs a (run v f) M ht j hj
  push Not at h
  rw [off a x (run v f) _ h]
  by_cases h' : ∃ j ∈ footprint g, (0 : ZMod L)+j = x
  · obtain ⟨j,hj,rfl⟩ := h'
    refine hs 0 f M ?_ j hj
    intro c hc
    have h₁ : -1 ≤ c ∧ c ≤ w g := Sign.readers_span g c hc
    rw [zero_add]
    exact hm _ (mem_band h₁.1 (by omega))
  push Not at h'
  rw [off 0 x f _ h']
  exact (hm _ (sub_band (by decide) (by omega) hx)).trans
    (le_add_of_le_of_nonneg (by linarith) (mul_nonneg (by positivity) (by linarith)))

end TetrominoDeposition.FiniteRing.Large
