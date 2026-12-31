/-
Le Chen. Proof of L:mix-cost: on a window of ages of the order M ρ, all
paths with a displacement of at most D M A² and one end near z cost h φ(d/h) up to ξ M A. The
bins of L:mix-bins are used at the ages of a grid, and joins of L:mix-a35 at the ends. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Costs.Compose
public import TetrominoDeposition.Shells.Costs.UpperBins
public import TetrominoDeposition.Shells.Costs.Bridges
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Costs

open Ages (Diagram)
open Shells.Dual (phi)
open Shells.Costs (window_index)
open Bins (Slopes connects_mono)

universe v

section OneSample

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- All paths of a duration between M ρ and 2 M ρ in [s, s + 4 M ρ], with a displacement of at most
D M A² and one end within M A² of z, cost h φ(d/h) up to ξ M A, and there is such a path. -/
def Band (s ρ M A D ξ z : ℝ) (ω : S) : Prop :=
  ∀ (r f : ℝ) (x y : ℤ), s ≤ r → f ≤ s + 4 * (M * ρ) → M * ρ ≤ f - r → f - r ≤ 2 * (M * ρ) →
    |(x:ℝ) - y| ≤ D * M * A ^ 2 → (|(x:ℝ) - z| ≤ M * A ^ 2 ∨ |(y:ℝ) - z| ≤ M * A ^ 2) →
      CostsAtLeast X r f x y ((f - r) * phi X.speed (((x:ℝ) - y) / (f - r)) - ξ * M * A) ω ∧
      Connects X r f x y ((f - r) * phi X.speed (((x:ℝ) - y) / (f - r)) + ξ * M * A) ω

/-- The indices of the centres of the bins. -/
def cells (R : ℝ) : Finset ℤ := Finset.Icc (-(⌊R⌋+2)) (⌊R⌋+2)

lemma cells_card {R : ℝ} (hR : 0 ≤ R) : ((cells R).card : ℝ) ≤ 2 * R + 5 := by
  have h0 := Int.floor_nonneg.2 hR
  rw [cells, Int.card_Icc]
  have h1 := Int.floor_le R
  have h2 : (((⌊R⌋+2+1 - (-(⌊R⌋+2))).toNat : ℕ) : ℝ) = ((⌊R⌋+2+1 - (-(⌊R⌋+2)) : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [h2]
  push_cast
  linarith

variable {X} {ω : S} {s ρ A Q P₀ D M z m B K ξ₁ : ℝ} {n : ℕ}

/-- The grid of ages. -/
lemma grid_age (hm : 0 < m) (hn : M * ρ = n * m) {t : ℝ} (h₁ : s ≤ t) (h₂ : t ≤ s + 4 * (M * ρ)) :
    (∃ i ∈ Finset.range (4 * n + 4), t + m / 2 ≤ s - 2 * m + i * m ∧
      s - 2 * m + i * m ≤ t + 3 / 2 * m) ∧
    ∃ i ∈ Finset.range (4 * n + 4), t - 3 / 2 * m ≤ s - 2 * m + i * m ∧
      s - 2 * m + i * m ≤ t - m / 2 := by
  have key {τ : ℝ} (k₁ : s - 2 * m ≤ τ) (k₂ : τ ≤ s + 4 * (M * ρ) + 3 / 2 * m) :
      ∃ i ∈ Finset.range (4 * n + 4), τ - m ≤ s - 2 * m + i * m ∧ s - 2 * m + i * m ≤ τ := by
    obtain ⟨i, hi, k₃, k₄⟩ := Shells.Costs.time_index (e := s - 2 * m) (R := 4 * n + 7 / 2) hm k₁
      (by rw [hn] at k₂; linarith)
    refine ⟨i, Finset.mem_range.2 ?_, by linarith, k₃⟩
    have h : ⌊(4 * n + 7 / 2 : ℝ)⌋₊ < 4 * n + 4 :=
      (Nat.floor_lt (by positivity)).2 (by push_cast; linarith)
    have := Finset.mem_range.1 hi
    omega
  constructor
  · obtain ⟨i, hi, k₁, k₂⟩ := key (τ := t + 3 / 2 * m) (by linarith) (by linarith)
    exact ⟨i, hi, by linarith, k₂⟩
  · obtain ⟨i, hi, k₁, k₂⟩ := key (τ := t - m / 2) (by linarith) (by linarith)
    exact ⟨i, hi, by linarith, k₂⟩

/-- The event of the bins and joins of the grid gives the bounds for all ages and sites. -/
theorem band_of (h : Slopes X ρ A Q P₀) (hD : 1 ≤ D) (hQ : 2 * D ≤ Q) (hM : 1 ≤ M) (hm : 0 < m)
    (hn : M * ρ = n * m) (hn6 : 6 ≤ n) (hAB : A ≤ B) (hs : 2 * m ≤ s)
    (hJ : ∀ k ∈ cells ((D + 1) * M),
      ω ∈ joinsNear X (s - 2 * m) m B (4 * n + 8) K (z + k * A ^ 2))
    (hB : ∀ i ∈ Finset.range (4 * n + 4), ∀ j ∈ Finset.range (4 * n + 4),
      ∀ k ∈ cells ((D + 1) * M), ∀ l ∈ cells ((D + 1) * M), M * ρ / 2 ≤ ((j:ℝ) - i) * m →
        |(z + l * A ^ 2) - (z + k * A ^ 2)| ≤ (D + 2) * M * A ^ 2 →
          ∀ x y : ℤ, |(x:ℝ) - (z + k * A ^ 2)| ≤ A ^ 2 → |(y:ℝ) - (z + l * A ^ 2)| ≤ A ^ 2 →
            let e := s - 2 * m + i * m
            let h := ((j:ℝ) - i) * m
            CostsAtLeast X e (e + h) x y (h * phi X.speed (((x:ℝ) - y) / h) - ξ₁ * (h / ρ) * A) ω ∧
              Connects X e (e + h) x y (h * phi X.speed (((x:ℝ) - y) / h) + ξ₁ * (h / ρ) * A) ω)
    (hξ₁ : 0 ≤ ξ₁) {ξ : ℝ}
    (hξ : 14 * D * P₀ * (3 / n) * M * A + 3 * ξ₁ * M * A + 2 * K ≤ ξ * M * A) :
    Band X s ρ M A D ξ z ω := by
  intro r f x y hr hf hh₁ hh₂ hd hend
  have hρ := h.r_pos
  have hA := h.A_pos
  have hM0 : 0 < M := by linarith
  have hH : 0 < M * ρ := by positivity
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn6' : (6:ℝ) ≤ n := by exact_mod_cast hn6
  have hA2 : 0 < A ^ 2 := by positivity
  have hMA : 0 < M * A ^ 2 := by positivity
  have em : m = M * ρ / n := by rw [hn]; field_simp
  have m6 : 6 * m ≤ M * ρ := by rw [hn]; gcongr
  -- the two centres
  have near (p : ℤ) (hp : |(p:ℝ) - z| ≤ (D + 1) * M * A ^ 2) :
      ∃ k ∈ cells ((D + 1) * M), |(p:ℝ) - (z + k * A ^ 2)| ≤ A ^ 2 := by
    obtain ⟨k, hk, h1⟩ := window_index (R := (D + 1) * M) hA2 (y := (p:ℝ) - z) (by linarith)
    exact ⟨k, hk, by rwa [← sub_sub]⟩
  have hx : |(x:ℝ) - z| ≤ (D + 1) * M * A ^ 2 := by
    rcases hend with k | k
    · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ D) hMA.le]
    · have := abs_sub_le (x:ℝ) y z
      linarith
  have hy : |(y:ℝ) - z| ≤ (D + 1) * M * A ^ 2 := by
    rcases hend with k | k
    · have := abs_sub_le (y:ℝ) x z
      rw [abs_sub_comm (y:ℝ) x] at this
      linarith
    · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ D) hMA.le]
  obtain ⟨k, hk, kx⟩ := near x hx
  obtain ⟨l, hl, ly⟩ := near y hy
  have hkl : |(z + l * A ^ 2) - (z + k * A ^ 2)| ≤ (D + 2) * M * A ^ 2 := by
    have e : (z + l * A ^ 2) - (z + k * A ^ 2) =
        ((x:ℝ) - (z + k * A ^ 2)) - ((y:ℝ) - (z + l * A ^ 2)) - (x - y) := by ring
    rw [e]
    have h1 := abs_sub (((x:ℝ) - (z + k * A ^ 2)) - ((y:ℝ) - (z + l * A ^ 2))) (x - y)
    have h2 := abs_sub ((x:ℝ) - (z + k * A ^ 2)) ((y:ℝ) - (z + l * A ^ 2))
    have h3 : A ^ 2 ≤ M * A ^ 2 := le_mul_of_one_le_left hA2.le hM
    linarith
  -- a join at one site
  have same (p : ℤ) (c : ℤ) (hc : c ∈ cells ((D + 1) * M)) (hp : |(p:ℝ) - (z + c * A ^ 2)| ≤ A ^ 2)
      (a b : ℝ) (ha : s - 2 * m ≤ a) (hb : b ≤ s + 4 * (M * ρ) + 3 / 2 * m) (h1 : m / 2 ≤ b - a)
      (h2 : b - a ≤ 2 * m) : Connects X a b p p K ω := by
    have h3 : A ^ 2 ≤ (4 * n + 8) * B ^ 2 := by
      have : A ^ 2 ≤ B ^ 2 := by gcongr
      nlinarith [sq_nonneg B]
    refine hJ c hc a b p p ha ?_ h1 h2 (hp.trans h3) (hp.trans h3)
    rw [hn] at hb
    linarith
  have small (g : ℝ) (hg : g ≤ 3 * (M * ρ)) : ξ₁ * (g / ρ) * A ≤ 3 * ξ₁ * M * A := by
    have : g / ρ ≤ 3 * M := by rw [div_le_iff₀ hρ]; linarith
    calc _ ≤ ξ₁ * (3 * M) * A := by gcongr
      _ = _ := by ring
  have η0 : 3 * m = 3 / n * (M * ρ) := by rw [em]; ring
  have hrf : r < f := by linarith
  constructor
  · obtain ⟨j, hj, j₁, j₂⟩ := (grid_age hm hn (by linarith) hf).1
    obtain ⟨i, hi, i₁, i₂⟩ := (grid_age hm hn hr (by linarith)).2
    have e1 : s - 2 * m + i * m + ((j:ℝ) - i) * m = s - 2 * m + j * m := by ring
    have g₁ : f - r ≤ ((j:ℝ) - i) * m := by linarith
    have g₂ : ((j:ℝ) - i) * m ≤ f - r + 3 * m := by linarith
    have c := (hB i hi j hj k hk l hl (by linarith) hkl x y kx ly).1
    rw [e1] at c
    have mv := age_move h (h₁ := f - r) (h₂ := ((j:ℝ) - i) * m) (η := 3 / n) hM0 (by linarith) hQ hd
      (by linarith) (by linarith) (by linarith)
      (by rw [← η0]; exact abs_le.2 ⟨by linarith, by linarith⟩)
    have sm := small (((j:ℝ) - i) * m) (by linarith)
    have hi0 : (0:ℝ) ≤ i * m := by positivity
    refine costs_mono (costs_inside (by linarith) (by linarith) hrf (by linarith)
      (same x k hk kx f _ (by linarith) (by linarith) (by linarith) (by linarith)) c
      (same y l hl ly _ r (by linarith) (by linarith) (by linarith) (by linarith))) (by linarith)
  · obtain ⟨j, hj, j₁, j₂⟩ := (grid_age hm hn (by linarith) hf).2
    obtain ⟨i, hi, i₁, i₂⟩ := (grid_age hm hn hr (by linarith)).1
    have e1 : s - 2 * m + i * m + ((j:ℝ) - i) * m = s - 2 * m + j * m := by ring
    have g₁ : ((j:ℝ) - i) * m ≤ f - r := by linarith
    have g₂ : f - r ≤ ((j:ℝ) - i) * m + 3 * m := by linarith
    have c := (hB i hi j hj k hk l hl (by linarith) hkl x y kx ly).2
    rw [e1] at c
    have mv := age_move h (h₁ := ((j:ℝ) - i) * m) (h₂ := f - r) (η := 3 / n) hM0 (by linarith) hQ hd
      (by linarith) (by linarith) (by linarith)
      (by rw [← η0]; exact abs_le.2 ⟨by linarith, by linarith⟩)
    have sm := small (((j:ℝ) - i) * m) (by linarith)
    refine connects_mono (connects_two (by linarith) (by linarith)
      (same x k hk kx _ f (by linarith) (by linarith) (by linarith) (by linarith))
      (connects_two (by linarith) (by linarith) c
        (same y l hl ly r _ (by linarith) (by linarith) (by linarith) (by linarith)))) (by linarith)

end OneSample

end TetrominoDeposition.Mix.Costs
