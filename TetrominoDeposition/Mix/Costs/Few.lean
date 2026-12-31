/-
Le Chen. Proof of L:mix-cost: all paths of one window cost at least -C
w^p B, where B is the scale of the duration. The tilted bound E:mix-44 without a tilt is used
at the ages of a grid and joins of L:mix-a35 at the two ends. A distant end is paid by the
displacement. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Costs.Band
public import TetrominoDeposition.Mix.Costs.Near
public import TetrominoDeposition.Mix.Costs.Parts
public import TetrominoDeposition.Mix.Costs.Weights
public import TetrominoDeposition.Mix.PathCostTarget
import TetrominoDeposition.Mix.Ordinary.Shape
import TetrominoDeposition.Mix.PathCost.Tilted
import TetrominoDeposition.Cell.QuietCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Costs

open Ages (Diagram)
open Shells.Costs (window_index)
open Cell (quiet_at)

/-- A site near the bin of index c, when its distance to z is known. -/
lemma index_small {p z b θ : ℝ} {c : ℤ} (hb : 0 < b) (h : |p - (z + c * b)| ≤ b)
    (hp : |p - z| ≤ (θ + 1) * b) : |(c:ℝ)| ≤ θ + 2 := by
  have h1 : |(c:ℝ)| * b ≤ (θ + 2) * b := by
    rw [← abs_of_pos hb, ← abs_mul, abs_of_pos hb]
    have e : (c:ℝ) * b = (p - z) - (p - (z + c * b)) := by ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith)
  exact le_of_mul_le_mul_right h1 hb

section OneSample

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {ω : S} {s H z w B A' J K C : ℝ} {k : ℕ}

/-- The events of the bins give the bound of one window. -/
theorem fewLower_of (hH : 1 ≤ H) (hB : 1 ≤ B) (hAB : A' ≤ B)
    (hBA : B ^ 2 ≤ 32 * A' ^ 2) (hs : H ≤ s) (hw : 1 ≤ w) (hk : 1 ≤ k) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (near : Near X s (4 * H) z (B ^ 2) (4 * H) ω)
    (joins : ∀ c ∈ cells (121 * H), ω ∈ joinsNear X (s - 2 * (H / 6)) (H / 6) A' 32
      (J * A' * level w c ^ k) (z + c * B ^ 2))
    (pays : ∀ (i j : ℕ), i ∈ Finset.range 28 → j ∈ Finset.range 28 → H ≤ ((j:ℝ) - i) * (H / 6) →
      ∀ c ∈ cells (121 * H), ∀ x y : ℤ, |(x:ℝ) - (z + c * B ^ 2)| ≤ B ^ 2 →
        let e := s - 2 * (H / 6) + i * (H / 6)
        CostsAtLeast X e (e + ((j:ℝ) - i) * (H / 6)) x y
          (|(x:ℝ) - y| / B - K * (4 + level w c) * B) ω)
    (paid : ∀ θ : ℝ, 0 ≤ θ →
      (5 * K + 2 * J) * (w + 2 * Real.log (6 + θ)) ^ k ≤ θ + C * w ^ (2 * k))
    {r f : ℝ} {x y : ℤ} (hin : InWindow s H (B ^ 2) z r f x y) :
    CostsAtLeast X r f x y (-(C * w ^ (2 * k) * B)) ω := by
  obtain ⟨hr, hf, h1, h2, hend⟩ := hin
  intro v hv q V hp
  have hB0 : 0 < B := by linarith
  have hB2 : 0 < B ^ 2 := by positivity
  have hB21 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have hd := (near r f v x y q V hr (by linarith) hf hv hp hend).1
  let θ := |(x:ℝ) - y| / B ^ 2
  have hθ : 0 ≤ θ := by positivity
  have eθ : θ * B ^ 2 = |(x:ℝ) - y| := div_mul_cancel₀ _ hB2.ne'
  have dist : |(x:ℝ) - z| ≤ (θ + 1) * B ^ 2 ∧ |(y:ℝ) - z| ≤ (θ + 1) * B ^ 2 := by
    have a1 := abs_sub_le (x:ℝ) y z
    have a2 := abs_sub_le (y:ℝ) x z
    rw [abs_sub_comm (y:ℝ) x] at a2
    have a3 := abs_nonneg ((x:ℝ) - y)
    rw [add_mul, eθ]
    rcases hend with h | h <;> constructor <;> linarith
  have bin (p : ℤ) (h : |(p:ℝ) - z| ≤ (θ + 1) * B ^ 2) : ∃ c ∈ cells (121 * H),
      |(p:ℝ) - (z + c * B ^ 2)| ≤ B ^ 2 ∧ level w c ≤ w + 2 * Real.log (6 + θ) := by
    obtain ⟨c, hc, h3⟩ := window_index (R := 121 * H) hB2 (y := (p:ℝ) - z) (by
      rw [add_mul, eθ] at h
      have : 121 * H ≤ 121 * H * B ^ 2 := le_mul_of_one_le_right (by linarith) hB21
      linarith)
    have h4 : |(p:ℝ) - (z + c * B ^ 2)| ≤ B ^ 2 := by rwa [← sub_sub]
    refine ⟨c, hc, h4, ?_⟩
    have h5 := index_small hB2 h4 h
    have h6 : Real.log (2 + |(c:ℝ)|) ≤ Real.log (6 + θ) :=
      Real.log_le_log (by positivity) (by linarith)
    unfold level
    linarith
  obtain ⟨a, ha, xa, la⟩ := bin x dist.1
  obtain ⟨b, hb, yb, lb⟩ := bin y dist.2
  have hm : 0 < H / 6 := by linarith
  have hn : 1 * H = ((6:ℕ):ℝ) * (H / 6) := by push_cast; ring
  obtain ⟨j, hj, j₁, j₂⟩ := (grid_age hm hn (t := f) (s := s) (by linarith) (by linarith)).1
  obtain ⟨i, hi, i₁, i₂⟩ := (grid_age hm hn (t := r) (s := s) hr (by linarith)).2
  have e1 : s - 2 * (H / 6) + i * (H / 6) + ((j:ℝ) - i) * (H / 6) = s - 2 * (H / 6) + j * (H / 6) :=
    by ring
  have c := pays i j hi hj (by linarith) a ha x y xa
  simp only at c
  rw [e1] at c
  have hi0 : (0:ℝ) ≤ i * (H / 6) := by positivity
  have j₃ := joins a ha f (s - 2 * (H / 6) + j * (H / 6)) x x (by linarith) (by linarith)
    (by linarith) (by linarith) (xa.trans hBA) (xa.trans hBA)
  have j₄ := joins b hb (s - 2 * (H / 6) + i * (H / 6)) r y y (by linarith) (by linarith)
    (by linarith) (by linarith) (yb.trans hBA) (yb.trans hBA)
  have main := costs_inside (by linarith) (by linarith) (by linarith : r < f) (by linarith)
    j₃ c j₄ v hv q V hp
  refine le_trans ?_ main
  -- the powers of the levels are paid by the displacement
  let U := w + 2 * Real.log (6 + θ)
  have hU : 1 ≤ U := by
    have : 0 ≤ Real.log (6 + θ) := Real.log_nonneg (by linarith)
    simp only [U]; linarith
  have pw {c : ℤ} (h : level w c ≤ U) : J * A' * level w c ^ k ≤ J * B * U ^ k := by
    have h0 : 0 ≤ level w c := by linarith [level_ge (w := w) c]
    gcongr
  have p₁ := pw la
  have p₂ := pw lb
  have p₃ : U ≤ U ^ k := le_self_pow₀ hU (by omega)
  have p₄ : K * (4 + level w a) * B ≤ 5 * K * U ^ k * B := by
    have : K * (4 + level w a) ≤ K * (5 * U ^ k) :=
      mul_le_mul_of_nonneg_left (by have : level w a ≤ U := la; linarith) hK
    calc _ ≤ K * (5 * U ^ k) * B := by gcongr
      _ = _ := by ring
  have p₅ := mul_le_mul_of_nonneg_right (paid θ hθ) hB0.le
  have p₆ : |(x:ℝ) - y| / B = θ * B := by simp only [θ]; field_simp
  rw [p₆]
  have e2 : (5 * K + 2 * J) * U ^ k * B = 5 * K * U ^ k * B + 2 * (J * B * U ^ k) := by ring
  change (5 * K + 2 * J) * U ^ k * B ≤ _ at p₅
  linarith

end OneSample

end TetrominoDeposition.Mix.Costs
