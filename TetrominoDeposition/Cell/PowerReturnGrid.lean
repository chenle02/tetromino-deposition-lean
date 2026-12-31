/-
Le Chen. The rounding of a real subinterval of the slab to the grid s₀ + j. Book,
Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerReturnTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Graphical

namespace Return

variable {s₀ σ τ : Time}

/-- The grid index at or below σ. -/
def gridLo (s₀ σ : Time) : ℕ := ⌊σ - s₀⌋₊

/-- The grid index at or above τ. -/
def gridHi (s₀ τ : Time) : ℕ := ⌈τ - s₀⌉₊

lemma gridLo_le (h : s₀ ≤ σ) : s₀ + (gridLo s₀ σ : Time) ≤ σ := by
  have h₁ : ((gridLo s₀ σ : ℕ) : Time) ≤ σ - s₀ := Nat.floor_le zero_le
  calc s₀ + (gridLo s₀ σ : Time) ≤ s₀ + (σ - s₀) := by gcongr
    _ = σ := add_tsub_cancel_of_le h

lemma le_gridHi (τ : Time) : τ ≤ s₀ + (gridHi s₀ τ : Time) := by
  have h₁ : τ - s₀ ≤ ((gridHi s₀ τ : ℕ) : Time) := Nat.le_ceil _
  calc τ ≤ s₀ + (τ - s₀) := le_add_tsub
    _ ≤ s₀ + (gridHi s₀ τ : Time) := by gcongr

/-- The rounded window stays in the slab. -/
lemma gridHi_le {L : ℕ} (h : τ ≤ s₀ + (L : Time)) : gridHi s₀ τ ≤ L := by
  refine Nat.ceil_le.2 ?_
  exact tsub_le_iff_left.2 h

lemma gridLo_le_gridHi (hs : s₀ ≤ σ) (h : σ ≤ τ) : gridLo s₀ σ ≤ gridHi s₀ τ := by
  have h₁ := gridLo_le hs
  have h₂ := le_gridHi (s₀ := s₀) τ
  have h₃ : s₀ + (gridLo s₀ σ : Time) ≤ s₀ + (gridHi s₀ τ : Time) := h₁.trans (h.trans h₂)
  exact_mod_cast (add_le_add_iff_left s₀).1 h₃

/-- Rounding out adds less than two units. -/
lemma grid_span (hs : s₀ ≤ σ) (h : σ ≤ τ) :
    ((gridHi s₀ τ - gridLo s₀ σ : ℕ) : ℝ) ≤ (τ:ℝ) - σ + 2 := by
  have hle := gridLo_le_gridHi hs h
  have e₁ : ((τ - s₀ : Time) : ℝ) = (τ:ℝ) - s₀ := NNReal.coe_sub (hs.trans h)
  have e₂ : ((σ - s₀ : Time) : ℝ) = (σ:ℝ) - s₀ := NNReal.coe_sub hs
  have h₁ : ((gridHi s₀ τ : ℕ) : ℝ) < (τ:ℝ) - s₀ + 1 := by
    have g : ((gridHi s₀ τ : ℕ) : Time) < (τ - s₀) + 1 := Nat.ceil_lt_add_one zero_le
    have g' : (((gridHi s₀ τ : ℕ) : Time) : ℝ) < (((τ - s₀) + 1 : Time) : ℝ) :=
      NNReal.coe_lt_coe.2 g
    push_cast at g'
    rw [e₁] at g'
    exact g'
  have h₂ : (σ:ℝ) - s₀ < ((gridLo s₀ σ : ℕ) : ℝ) + 1 := by
    have g : (σ - s₀ : Time) < ((gridLo s₀ σ : ℕ) : Time) + 1 := Nat.lt_floor_add_one _
    have g' : ((σ - s₀ : Time) : ℝ) < ((((gridLo s₀ σ : ℕ) : Time) + 1 : Time) : ℝ) :=
      NNReal.coe_lt_coe.2 g
    push_cast at g'
    rw [e₂] at g'
    exact g'
  rw [Nat.cast_sub hle]
  linarith

/-- The reward asked on the rounded window: v times the rounded duration, less
2 v for the rounding. The speed is nonnegative. -/
lemma grid_reward {v g q : ℝ} (hv : 0 ≤ v) (hs : s₀ ≤ σ) (h : σ ≤ τ)
    (hq : v * ((τ:ℝ) - σ) + g ≤ q) :
    v * ((gridHi s₀ τ - gridLo s₀ σ : ℕ) : ℝ) + (g - 2*v) ≤ q := by
  have := mul_le_mul_of_nonneg_left (grid_span hs h) hv
  linarith

end Return

end TetrominoDeposition.Cell
