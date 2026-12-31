/-
Le Chen. Total reward and displacement from bounded increments. Book, Chapter 16 (E:tt-strip).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.Mesh

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical PhysicalScaleRatio

variable {m : ℕ} {A L ζ W : ℝ}

/-- Subtract the constant step size before comparing two mesh points. -/
lemma steps {f : ℕ → ℝ} {k : ℝ} (h : ∀ i < m, f i - f (i+1) ≤ k)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    f i - f j ≤ ((j:ℝ) - i) * k := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    push_cast
    linarith only [ih (by omega), h j hj]

/-- A bound on every piece from above and one bound on the total from
below give a lower bound on each piece, with slack of one upper bound. -/
lemma piece_lower {b u v s t : ℝ} {d : ℕ → ℤ}
    (hL : 0 < L) (hA : 0 < A) (hu : 0 < u) (hb : b ≤ m * u)
    (ht : t = m * s) (hm : d m = 0)
    (htot : -L * b ≤ (d 0:ℝ) - t*v)
    (hup : ∀ j < m, ((d j:ℝ) - d (j+1) - s*v) / u ≤ A)
    {i : ℕ} (hi : i < m) :
    -((m:ℝ)*(L+A)) ≤ ((d i:ℝ) - d (i+1) - s*v) / u := by
  let f (j : ℕ) := (d j:ℝ) + j*s*v
  have h (j : ℕ) (hj : j < m) : f j - f (j+1) ≤ A*u := by
    dsimp [f]
    push_cast
    linarith only [(div_le_iff₀ hu).mp (hup j hj)]
  have h₁ := steps h (Nat.zero_le _) hi.le
  have h₂ := steps h (Nat.succ_le_of_lt hi) le_rfl
  dsimp [f] at h₁ h₂
  rw [hm] at h₂
  push_cast at h₁ h₂
  rw [ht] at htot
  apply (le_div_iff₀ hu).mpr
  linarith only [h₁,h₂,htot,mul_le_mul_of_nonneg_left hb hL.le,mul_pos hA hu]

/-- The displacement bound is one-sided. For the opposite direction use
the unused part of the path and the terminal lower bound. -/
lemma grid_error {p : ℕ → ℤ} {z : ℝ} (hm : 1 ≤ m) (hζ : 0 < ζ) (hW : 0 < W)
    (hy : |(p m:ℝ)-z| ≤ ζ*W)
    (hd : (1-ζ/4)*W ≤ (p 0:ℝ) - p m)
    (hs : ∀ j < m, (p j:ℝ) - p (j+1) ≤ (1+ζ/4)*(W/m))
    {i : ℕ} (hi : i ≤ m) :
    |(p i:ℝ) - z - ((m:ℝ)-i)*(W/m)| ≤ 2*ζ*W := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hi' : (i:ℝ) ≤ m := by exact_mod_cast hi
  have h₁ := steps (f := fun j => (p j:ℝ)) hs (Nat.zero_le i) hi
  have h₂ := steps (f := fun j => (p j:ℝ)) hs hi le_rfl
  have h₃ := mul_le_mul_of_nonneg_right hi' (show 0 ≤ ζ * (W / m) by positivity)
  have h₄ : (m:ℝ)*(W/m) = W := by field_simp
  have h₅ : (m:ℝ)*(ζ*(W/m)) = ζ*W := by rw [mul_left_comm,h₄]
  have h₆ : 0 ≤ (i:ℝ)*(ζ*(W/m)) := by positivity
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  push_cast at h₁
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hy₁,hy₂,hd,mul_pos hζ hW]

end TetrominoDeposition.Cell.PhysicalConfinement
