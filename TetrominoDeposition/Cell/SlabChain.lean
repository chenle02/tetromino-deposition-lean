/-
Le Chen. A best continuation, cut at the levels of the slabs. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SlabRise
public import TetrominoDeposition.Cell.SlabAlong

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Cell.Slab

open Graphical SpatialTest IncrementSupply Traced

variable {n : Counts}

/-- One step of a best continuation. -/
lemma best_step (hn : good n) (b : Marks) {σ τ : Time} (h : σ ≤ τ) (y : ℤ) :
    ∃ z q : ℤ, passage n b σ τ z y = (q : WithBot ℤ) ∧ rest n b τ y ≤ q + rest n b σ z := by
  obtain ⟨z₀,q₀,h₀,hle⟩ := flat_start (b := b) (i := y) hn (zero_le (a := τ))
  rw [← rest_eq hn] at hle
  obtain ⟨z,hz⟩ := (cut_max (b := b) (x := z₀) (y := y) hn (zero_le (a := σ)) h).1
  dsimp only at hz
  rw [h₀] at hz
  have h₁ : passage n b 0 σ z₀ z ≠ ⊥ := fun e => by
    rw [e, WithBot.bot_add] at hz; exact WithBot.coe_ne_bot hz.symm
  have h₂ : passage n b σ τ z y ≠ ⊥ := fun e => by
    rw [e, WithBot.add_bot] at hz; exact WithBot.coe_ne_bot hz.symm
  obtain ⟨q₁,e₁⟩ := WithBot.ne_bot_iff_exists.1 h₁
  obtain ⟨q₂,e₂⟩ := WithBot.ne_bot_iff_exists.1 h₂
  rw [← e₁, ← e₂] at hz
  have e : q₁ + q₂ = q₀ := by exact_mod_cast hz
  have r := below_rest hn e₁.le
  refine ⟨z,q₂,e₂.symm,?_⟩
  have : (q₁:ℝ) + q₂ = q₀ := by exact_mod_cast e
  linarith

theorem chain_exists (hn : good n) (B : Bits) (s : Time) (ℓ k : ℕ) {g : ℝ} (hg : 0 ≤ g) (i : ℤ) :
    ∃ x q : ℕ → ℤ, Chain n B s ℓ k g i x q := by
  choose Z Q h₁ h₂ using fun (j : ℕ) (y : ℤ) =>
    best_step hn (marks B) (level_anti s ℓ j.le_succ) y
  let x : ℕ → ℤ := fun j => Nat.rec i (fun j y => Z j y) j
  have hs : ∀ j, x (j+1) = Z j (x j) := fun _ => rfl
  have h : ∀ k, rest n (marks B) s i ≤
      ∑ j ∈ Finset.range k, (Q j (x j) : ℝ) + rest n (marks B) (level s ℓ k) (x k) := by
    intro k
    induction k with
    | zero =>
      rw [Finset.sum_range_zero, zero_add, show level s ℓ 0 = s by simp [level]]
      exact le_rfl
    | succ k ih =>
      rw [Finset.sum_range_succ, hs]
      have := h₂ k (x k)
      linarith
  refine ⟨x,fun j => Q j (x j),rfl,fun j _ => by rw [hs]; exact h₁ j (x j),?_⟩
  have := h k
  linarith

end TetrominoDeposition.Cell.Slab
