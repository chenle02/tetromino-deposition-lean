/-
Le Chen. A common-launch level with the required tail ratio. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.ScaleWidth
public import TetrominoDeposition.Shells.Common.ScaleTail
public import TetrominoDeposition.Shells.Common.ScaleSteps
public import TetrominoDeposition.Shells.Common.ScaleDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales Shape)

lemma choose_level {A C D m δ : ℝ} (ha : 0 < A) (hc : 0 < C) (hd : 2 ≤ D)
    (hm : 1 ≤ m) (hdlt : 0 < δ) (hdle : δ ≤ 1) :
    ∀ᶠ k : ℕ in atTop, ∀ B : ℝ, 0 < B → ∀ p : ℝ → ℝ, AntitoneOn p (Ioi 0) →
      p (C*B) ≤ δ/20000 → Real.exp (-A*k) ≤ p (Real.sqrt ((k:ℝ)/D)*B) →
      ∃ x, 2*m*B ≤ x ∧ x ≤ Real.sqrt ((k:ℝ)/D)*B ∧
        10000*(p (x-m*B))^2 ≤ δ*p x := by
  let L := max C (2*m)
  have hc' : C ≤ L := le_max_left _ _
  have hL : 2*m ≤ L := le_max_right _ _
  have hL₀ := hc.trans_le hc'
  have hd₀ : 0 < D := by linarith
  have hm₀ := zero_lt_one.trans_le hm
  filter_upwards [scale_steps ha hd₀ hm₀ L] with k hk B hB p hp h₀ h₁
  obtain ⟨n,hn,ha'⟩ := hk
  let u := fun i : ℕ => (L + i*m)*B
  have hpos (i : ℕ) : 0 < u i := by unfold u; positivity
  have hu (i : ℕ) (hi : i ≤ n) : u i ≤ Real.sqrt ((k:ℝ)/D)*B := by
    apply mul_le_mul_of_nonneg_right _ hB.le
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hm₀.le) L).trans hn
  have hl (i : ℕ) (hi : i ≤ n) : Real.exp (-(A*k)) ≤ p (u i) := by
    rw [← neg_mul]
    exact h₁.trans (hp (hpos i) ((hpos i).trans_le (hu i hi)) (hu i hi))
  have hstart : p (u 0) ≤ δ/20000 := by
    refine (hp (mul_pos hc hB) (hpos 0) ?_).trans h₀
    simpa only [u,Nat.cast_zero,zero_mul,add_zero] using mul_le_mul_of_nonneg_right hc' hB.le
  obtain ⟨i,hi,hs⟩ := scale_drop hdlt hdle ha' (fun i => p (u i)) hl hstart
  have hlow : 2*m ≤ L + ((i+1:ℕ):ℝ)*m := hL.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨u (i+1),mul_le_mul_of_nonneg_right hlow hB.le,hu (i+1) hi,?_⟩
  have he : u (i+1) - m*B = u i := by unfold u; rw [Nat.cast_add,Nat.cast_one]; ring
  rwa [he]

end TetrominoDeposition.Shells.Common
