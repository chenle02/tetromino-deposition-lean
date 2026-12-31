/-
Le Chen. Right-hand grid for signed excess displacements. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcessTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Cell.PhysicalExcess

/-- Round each point of a real grid down. An integer covered from the right
is still covered from the right, even if some grid points coincide. -/
def rightSite (z D e b : ℝ) (k : ℕ) : ℤ :=
  ⌊z - D * b ^ 2 + k * (e / 4 * b ^ 2)⌋

def gridCount (D e : ℝ) : ℕ := ⌈8 * D / e⌉₊ + 1

def gridRadius (e b : ℝ) : ℕ := ⌈e / 4 * b ^ 2⌉₊

lemma grid_mesh {z D e b : ℝ} {y : ℤ} (he : 0 < e) (hb : 0 < b)
    (hy : |(y : ℝ) - z| ≤ D * b ^ 2) :
    ∃ k ∈ Finset.range (gridCount D e), y ≤ rightSite z D e b k ∧
      (rightSite z D e b k : ℝ) - y ≤ e / 4 * b ^ 2 := by
  let a := z - D * b ^ 2
  let l := e / 4 * b ^ 2
  have hl : 0 < l := by unfold l; positivity
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  have hya : 0 ≤ (y : ℝ) - a := by dsimp [a]; linarith
  let k := ⌈((y : ℝ) - a) / l⌉₊
  have hk : k ≤ ⌈8 * D / e⌉₊ := by
    apply Nat.ceil_mono
    apply (div_le_iff₀ hl).mpr
    calc
      (y : ℝ) - a ≤ 2 * (D * b ^ 2) := by dsimp [a]; linarith
      _ = 8 * D / e * l := by unfold l; field_simp; ring
  refine ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),?_,?_⟩
  · apply Int.le_floor.mpr
    have hlo := (div_le_iff₀ hl).mp (Nat.le_ceil (((y : ℝ) - a) / l))
    change (y : ℝ) - a ≤ k * l at hlo
    change (y : ℝ) ≤ a + k * l
    linarith
  · have hhi : (k : ℝ) * l < (y : ℝ) - a + l := by
      have hm := mul_lt_mul_of_pos_right
        (Nat.ceil_lt_add_one (div_nonneg hya hl.le)) hl
      rw [add_mul,div_mul_cancel₀ _ hl.ne',one_mul] at hm
      exact hm
    change (⌊a + k * l⌋ : ℝ) - y ≤ l
    linarith [Int.floor_le (a + k * l)]

lemma grid_radius {e b : ℝ} (he : 0 < e) (hb : 1 ≤ b) :
    1 ≤ gridRadius e b ∧ Real.sqrt (gridRadius e b) ≤ Real.sqrt (e / 4 + 1) * b := by
  have hb' : 0 < b := by linarith
  refine ⟨Nat.ceil_pos.mpr (by positivity),?_⟩
  have hc : (gridRadius e b : ℝ) ≤ (e / 4 + 1) * b ^ 2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ e / 4 * b ^ 2 by positivity)
    change (gridRadius e b : ℝ) < _ at h
    nlinarith
  have h := Real.sqrt_le_sqrt hc
  rwa [Real.sqrt_mul (by positivity),Real.sqrt_sq hb'.le] at h

end TetrominoDeposition.Cell.PhysicalExcess
