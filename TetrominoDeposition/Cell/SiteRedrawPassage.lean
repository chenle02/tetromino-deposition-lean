/-
Le Chen. Site redraw proof, paths through words and passage values: in a large box the paths
of the word between two times are the passages of the line, so a counted site is one that a
path of the word reaches with a large enough score. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SiteRedrawWalk
public import TetrominoDeposition.Cell.PowerRateTrace
public import TetrominoDeposition.Cell.LineWord
public import TetrominoDeposition.Cell.FixedCountTarget

@[expose] public section
noncomputable section

open Function Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {n : Counts} {s t : Time} {U : List Letter} {x y k q : ℤ}

/-- Each letter earns at most one. -/
lemma Walk.le_length (h : Walk U x k q) : q ≤ U.length := by
  induction h with
  | nil x => simp
  | skip _ _ ih => rw [List.length_cons]; push_cast; omega
  | stay _ _ ih => rw [List.length_cons]; push_cast; omega
  | move _ _ _ _ ih => rw [List.length_cons]; push_cast; omega

/-- In a large box the paths from y down to x are bounded by the passage value, and
one of them attains it. The box serves every x and all the bits. -/
theorem walk_passage (hn : good n) (hst : s ≤ t) (y : ℤ) :
    ∀ᶠ Λ : Finset ℤ in atTop, ∀ (B : Bits) (J : List Key), schedule n Λ s t J → ∀ x : ℤ,
      (∀ p : ℤ, Walk (letters B J) y x p → (p : WithBot ℤ) ≤ passage n (marks B) s t x y) ∧
      ∀ q : ℤ, passage n (marks B) s t x y = (q : WithBot ℤ) → Walk (letters B J) y x q := by
  filter_upwards [eventually_flow hn hst y] with Λ hΛ B J hJ x
  have word : ∀ g : Profile ℝ,
      flow realStep n (marks B) s g t y = (letters B J).foldr readRow g y := by
    intro g
    rw [hΛ B g, hJ.flow_eq hn]
  have lower : ∀ p : ℤ, Walk (letters B J) y x p →
      (p : WithBot ℤ) ≤ passage n (marks B) s t x y := by
    intro p hp
    let m : ℝ := (letters B J).length - p + 1
    let g : Profile ℝ := Function.update (fun _ => 0) x m
    have gx : g x = m := by simp [g]
    obtain ⟨⟨cs,x',q'⟩,hmem,hval⟩ :=
      (profile_max (b := marks B) (s := s) (t := t) (y := y) hn g).1
    have hval' : g x' + (q':ℝ) = (letters B J).foldr readRow g y := hval.trans (word g)
    have h₁ : (p:ℝ) + m ≤ g x' + (q':ℝ) := by
      rw [hval', ← gx]; exact hp.le_fold g
    by_cases hx : x' = x
    · subst hx
      rw [gx] at h₁
      have h₂ : p ≤ q' := by
        have : (p:ℝ) ≤ q' := by linarith
        exact_mod_cast this
      exact (WithBot.coe_le_coe.2 h₂).trans (best_weight hn hst ⟨cs,hmem⟩)
    · exfalso
      have g0 : g x' = 0 := by simp [g, hx]
      have h₂ : (0:ℝ) + (q':ℝ) ≤ (letters B J).foldr readRow (fun _ => 0) y := by
        rw [← word]
        exact (profile_max (b := marks B) (s := s) (t := t) (y := y) hn (fun _ => 0)).2
          ⟨(cs,x',q'),hmem,rfl⟩
      obtain ⟨k,r,w,e⟩ := exists_walk (letters B J) (fun _ => 0) y
      have h₃ : (r:ℝ) ≤ (letters B J).length := by exact_mod_cast w.le_length
      rw [e] at h₂
      simp only [g0, m] at h₁
      linarith
  refine ⟨lower,fun q hq => ?_⟩
  obtain ⟨⟨cs,hr⟩,-⟩ := (passage_coe hn hst).1 hq
  let m : ℝ := (letters B J).length - q + 1
  let g : Profile ℝ := Function.update (fun _ => 0) x m
  have gx : g x = m := by simp [g]
  obtain ⟨k,r,w,e⟩ := exists_walk (letters B J) g y
  have h₁ : m + (q:ℝ) ≤ (r:ℝ) + g k := by
    rw [← e, ← word, ← gx]
    exact (profile_max (b := marks B) (s := s) (t := t) (y := y) hn g).2 ⟨(cs,x,q),hr,rfl⟩
  by_cases hk : k = x
  · subst hk
    rw [gx] at h₁
    have h₂ : q ≤ r := by
      have : (q:ℝ) ≤ r := by linarith
      exact_mod_cast this
    have h₃ : r ≤ q := by
      have := lower r w
      rw [hq] at this
      exact WithBot.coe_le_coe.1 this
    rw [le_antisymm h₂ h₃]
    exact w
  · exfalso
    have g0 : g k = 0 := by simp [g, hk]
    have h₂ : (r:ℝ) ≤ (letters B J).length := by exact_mod_cast w.le_length
    simp only [g0, m] at h₁
    linarith

open IncrementSupply FixedCount in
/-- In a large box a site is counted when a path of the word reaches it and earns,
with the remaining score there, at least the best score less h. -/
theorem sites_walk (hn : good n) (hst : s ≤ t) (y : ℤ) :
    ∀ᶠ Λ : Finset ℤ in atTop, ∀ (B : Bits) (J : List Key), schedule n Λ s t J →
      ∀ (i : ℤ) (h : ℝ), i ∈ sites n (marks B) t s y h ↔
        ∃ q : ℤ, Walk (letters B J) y i q ∧
          rest n (marks B) t y - h ≤ (q:ℝ) + rest n (marks B) s i := by
  filter_upwards [walk_passage hn hst y] with Λ hΛ B J hJ i h
  obtain ⟨h₁,h₂⟩ := hΛ B J hJ i
  rw [sites, mem_ofPred_eq, right]
  constructor
  · intro hi
    by_cases hb : passage n (marks B) s t i y = ⊥
    · simp [hb, lift] at hi
    · obtain ⟨q,hq⟩ := WithBot.ne_bot_iff_exists.1 hb
      refine ⟨q,h₂ q hq.symm,?_⟩
      rw [← hq, lift, WithBot.map_coe, ← WithBot.coe_add, WithBot.coe_le_coe] at hi
      exact hi
  · rintro ⟨q,w,hq⟩
    have hp := h₁ q w
    have hb : passage n (marks B) s t i y ≠ ⊥ := fun e => by simp [e] at hp
    obtain ⟨q',hq'⟩ := WithBot.ne_bot_iff_exists.1 hb
    rw [← hq'] at hp ⊢
    have hqq : (q:ℝ) ≤ q' := by exact_mod_cast WithBot.coe_le_coe.1 hp
    rw [lift, WithBot.map_coe, ← WithBot.coe_add, WithBot.coe_le_coe]
    linarith

end Competition

end TetrominoDeposition.Cell
