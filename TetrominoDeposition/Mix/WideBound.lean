/-
Le Chen. One event bounds the excess of the paths to all outputs, if the
bound is allowed to grow with a small slope. The outputs are covered by intervals of length
about A². Book, Chapter 19, proof of E:mix-14.
-/
module

public import TetrominoDeposition.Mix.SlabTested
public import TetrominoDeposition.Mix.DisplacementTarget
public import TetrominoDeposition.Cell.PhysicalModulusEst

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Ages Graphical Cell
open Ages (Diagram)
open Ages.Diagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The bound u A + ε |y| / A for the excess of a path to y, with half its penalty kept. -/
def wideTest (r A u ε : ℝ) (x y : ℤ) (q : ℝ) : Prop :=
  q - r * X.speed 0 + |(x:ℝ) - y| / (2 * A) ≤ u * A + ε * |(y:ℝ)| / A

lemma bin_cover {A : ℝ} (hA : 1 ≤ A) (y : ℤ) :
    ∃ n : ℕ, (n:ℝ) * A ^ 2 / 2 ≤ |(y:ℝ)| ∧
      (y ∈ Icc ((n:ℤ) * ⌊A ^ 2⌋₊) ((n + 1 : ℤ) * ⌊A ^ 2⌋₊) ∨
        y ∈ Icc (-((n + 1 : ℤ) * ⌊A ^ 2⌋₊)) (-((n:ℤ) * ⌊A ^ 2⌋₊))) := by
  have h1 : (1:ℝ) ≤ A ^ 2 := one_le_pow₀ hA
  have hw : 1 ≤ ⌊A ^ 2⌋₊ := Nat.one_le_floor_iff _ |>.2 h1
  have hw' : A ^ 2 ≤ 2 * (⌊A ^ 2⌋₊ : ℝ) := by
    have a := Nat.lt_floor_add_one (A ^ 2)
    have b : (1:ℝ) ≤ (⌊A ^ 2⌋₊ : ℝ) := by exact_mod_cast hw
    linarith
  set w := ⌊A ^ 2⌋₊
  let n := y.natAbs / w
  have n1 : n * w ≤ y.natAbs := Nat.div_mul_le_self _ _
  have n2 : y.natAbs ≤ (n + 1) * w := by
    have h1 := Nat.div_add_mod y.natAbs w
    have h2 := Nat.mod_lt y.natAbs hw
    rw [add_mul, one_mul, mul_comm]
    exact h1.symm.le.trans (Nat.add_le_add_left h2.le _)
  have z1 : (n:ℤ) * w ≤ |y| := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast n1
  have z2 : |y| ≤ (n + 1 : ℤ) * w := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast n2
  refine ⟨n, ?_, ?_⟩
  · have r1 : (n:ℝ) * w ≤ |(y:ℝ)| := by exact_mod_cast z1
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · rcases abs_cases y with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl ⟨by rw [← h]; exact z1, by rw [← h]; exact z2⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- **All outputs at once.** The bound of L:mix-a7 on intervals of length 2A² is summed over the
line. The duration r may be any time up to s, and the interval of time may start anywhere. -/
theorem wide_bound {s A b U u ε : ℝ} (hA : 1 ≤ A) (hb : 0 < b) (hU : 0 < U) (hu : 0 < u)
    (hε : 0 < ε)
    (hd : ∀ z : ℝ, 0 < z → ∀ i j : ℤ, i ≤ j → (j:ℝ) - i ≤ 2 * A ^ 2 →
      X.law.real (X.excess 0 s (1 / A) A 0 s z i j) ≤ U * Real.exp (-(b * z)))
    {e r : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r) (hrs : r ≤ s) :
    X.law.real (tested X e r (wideTest X r A u ε))ᶜ ≤
      2 * U / (1 - Real.exp (-(b * ε / 2))) * Real.exp (-(b * u)) := by
  have A0 : 0 < A := one_pos.trans_le hA
  have m₁ := tested_law X he hr (wideTest X r A u ε)
  have m₂ := tested_law X (sub_nonneg.2 hrs) hr (wideTest X r A u ε)
  rw [probReal_compl_eq_one_sub₀ m₁.1, m₁.2, ← m₂.2, ← probReal_compl_eq_one_sub₀ m₂.1]
  let w := ⌊A ^ 2⌋₊
  let E := fun (n : ℕ) => X.excess 0 s (1 / A) A 0 s (u + ε * n / 2) ((n:ℤ) * w) ((n + 1 : ℤ) * w) ∪
    X.excess 0 s (1 / A) A 0 s (u + ε * n / 2) (-((n + 1 : ℤ) * w)) (-((n:ℤ) * w))
  have sub : (tested X (s - r) r (wideTest X r A u ε))ᶜ ⊆ ⋃ n, E n := by
    intro ω h
    simp only [tested, wideTest, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at h
    obtain ⟨x, y, q, hq, h⟩ := h
    obtain ⟨n, hn, hy⟩ := bin_cover hA y
    have bd : (u + ε * n / 2) * A < q - r * X.speed 0 + 1 / A / 2 * |(x:ℝ) - y - 0 * r| := by
      rw [zero_mul, sub_zero, show 1 / A / 2 * |(x:ℝ) - y| = |(x:ℝ) - y| / (2 * A) by
        rw [div_div, one_div_mul_eq_div, mul_comm A]]
      refine lt_of_le_of_lt ?_ h
      have : ε * (n * A ^ 2 / 2) / A ≤ ε * |(y:ℝ)| / A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn hε.le) A0.le
      have e₁ : ε * (n * A ^ 2 / 2) / A = ε * n / 2 * A := by field_simp
      linarith
    exact mem_iUnion.2 ⟨n, hy.imp (fun hy => ⟨r, ⟨hr, hrs⟩, y, hy, x, q, hq, bd⟩)
      fun hy => ⟨r, ⟨hr, hrs⟩, y, hy, x, q, hq, bd⟩⟩
  set ρ := Real.exp (-(b * ε / 2)) with hρ
  have ρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by have := mul_pos hb hε; linarith)
  have ρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hw : ((w:ℤ):ℝ) ≤ A ^ 2 := by
    rw [Int.cast_natCast]
    exact Nat.floor_le (sq_nonneg A)
  have w0 : (0:ℤ) ≤ w := Int.natCast_nonneg _
  have hE (n : ℕ) : X.law.real (E n) ≤ 2 * U * Real.exp (-(b * u)) * ρ ^ n := by
    have hz : 0 < u + ε * n / 2 := by positivity
    have h₁ := hd _ hz ((n:ℤ) * w) ((n + 1 : ℤ) * w) (by linarith)
      (by push_cast at hw ⊢; nlinarith [sq_nonneg A])
    have h₂ := hd _ hz (-((n + 1 : ℤ) * w)) (-((n:ℤ) * w)) (by linarith)
      (by push_cast at hw ⊢; nlinarith [sq_nonneg A])
    have e₁ : Real.exp (-(b * (u + ε * n / 2))) = Real.exp (-(b * u)) * ρ ^ n := by
      rw [hρ, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      ring
    rw [e₁] at h₁ h₂
    refine (measureReal_union_le _ _).trans ?_
    linarith
  have hs := (summable_geometric_of_lt_one ρ0 ρ1).mul_left (2 * U * Real.exp (-(b * u)))
  refine (measureReal_mono sub).trans ((PhysicalModulus.measureReal_iUnion_le_tsum
    (fun n => by positivity) hs hE).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one ρ0 ρ1]
  ring

end TetrominoDeposition.Mix
