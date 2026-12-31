/-
Le Chen. **L:mix-tilt**, the mean of the tilted score and the exponential
moment of its maximum over a cell, from L:mix-a38, L:mix-a36 and the bounds of L:mix-a33 at a
tilt. The share η comes first, then the parameter H, then the number m₀ and the first lengths.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.TiltedSupplyTarget
import TetrominoDeposition.Mix.TiltedOneBlock
import TetrominoDeposition.Mix.TiltedVariable
import TetrominoDeposition.Mix.TiltedBound
import TetrominoDeposition.Ages.SpeedInputSpread

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Graphical Cell
open TiltedMean

/-- **L:mix-tilt.** -/
theorem tiltedMeanSupply.{v} : TiltedMeanSupply.{v} := by
  intro _ _ _ hT hJ hV P ε hP hε hε₁
  obtain ⟨B, L, hB, hL, hblock⟩ := one_block hT hJ hV (by linarith : 0 ≤ P)
  obtain ⟨W, hW, hweight⟩ := weight_total
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = L + 2 * B + 2 := ⟨_, rfl⟩
  have hQ₀ : 0 < Q := by linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (1 / 4) (ε / (64 * Q)) := ⟨_, rfl⟩
  have hη₀ : 0 < η := by rw [hη]; exact lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1 / 4 := by rw [hη]; exact min_le_left _ _
  have hηQ : η * Q ≤ ε / 64 := by
    have : η ≤ ε / (64 * Q) := by rw [hη]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hηL : L * η ≤ ε / 64 := by nlinarith
  have hηB : η * (2 * B + 1) ≤ ε / 64 := by nlinarith
  have hηη : η * η ≤ ε / 64 := by nlinarith
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = max (1 / η ^ 2) (4 * Real.log (2 * W) / ε) := ⟨_, rfl⟩
  have hHη : 1 ≤ H * η ^ 2 := by
    have : 1 / η ^ 2 ≤ H := by rw [hH]; exact le_max_left _ _
    rwa [div_le_iff₀ (by positivity)] at this
  have hH₁ : 1 ≤ H := by
    have h : η ^ 2 ≤ 1 := pow_le_one₀ hη₀.le (by linarith)
    have : 0 < H := by rw [hH]; exact lt_max_of_lt_left (by positivity)
    nlinarith
  have hlog : Real.log (2 * W) ≤ H * (ε / 4) := by
    have : 4 * Real.log (2 * W) / ε ≤ H := by rw [hH]; exact le_max_right _ _
    rw [div_le_iff₀ hε] at this
    linarith
  obtain ⟨m₀, r₀, hr₀, hblock⟩ := hblock η H hη₀ hη₁ hH₁
  refine ⟨η, H, max (max m₀ 1) ⌈4 / η⌉₊, r₀, hη₀, hη₁, by linarith,
    (le_max_right _ _).trans (le_max_left _ _), ?_, hr₀, ?_⟩
  · exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  intro S _ X m r A u hm hr hA hu
  have := X.prob
  obtain ⟨hηm, ha, hcell⟩ := hblock S X m r A u
    (((le_max_left _ _).trans (le_max_left _ _)).trans hm) hr hA hu
  obtain ⟨-, -, hg₁, hg₂⟩ := share_bounds hη₁ hηm
  have hA₀ : 0 < A := by linarith [hA.1]
  have hr₁ : 0 < r := by linarith [hr₀ m]
  have hm₁ : (0:ℝ) < m := by
    have : 1 ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hm
    exact_mod_cast this
  have hM : 0 < m * A := by positivity
  have hl : 0 < (m:ℝ) - ⌈η * m⌉₊ := by linarith
  intro a k
  have had : a = flatMean X m r A u := rfl
  rw [← had] at ha hcell
  have hκ : 0 < H / (m * A) := by positivity
  -- the moment for N blocks
  have hN : ∀ (N : ℕ) (e z : ℝ), 0 ≤ e → ∃ G : Counts × Marks → ℝ, Measurable G ∧
      (∀ᵐ ω ∂X.law, ∀ y : ℤ, |(y:ℝ) - z| ≤ η * m * A ^ 2 / 2 →
        X.score e (N * (((m:ℝ) - ⌈η * m⌉₊) * r)) (u / A) y ω -
          N * (((m:ℝ) - ⌈η * m⌉₊) * r) * X.speed 0 ≤
            G (slabRecord X e (N * (((m:ℝ) - ⌈η * m⌉₊) * r)) ω)) ∧
      Integrable (fun ω => Real.exp (H / (m * A) *
        G (slabRecord X e (N * (((m:ℝ) - ⌈η * m⌉₊) * r)) ω))) X.law ∧
      ∫ ω, Real.exp (H / (m * A) * G (slabRecord X e (N * (((m:ℝ) - ⌈η * m⌉₊) * r)) ω)) ∂X.law ≤
        Real.exp (H * N * (a + ε / 2)) := by
    intro N e z he
    have hb := blocks X (by positivity : 0 ≤ η / A) (by positivity : 0 < η * m * A ^ 2) hκ.le
      (mul_nonneg hl.le hr₁.le) hcell N
    have hκη : H / (m * A) * (η / A) * (η * m * A ^ 2) = H * η ^ 2 := by field_simp
    rw [hκη] at hb
    refine cell_variable hκ (by positivity) (Real.exp_pos _).le hb ?_ he z
    have h₁ : ENNReal.ofReal (2 * Real.exp (H * (a + L * η))) *
        ∑' j : ℤ, stepWeight (H * η ^ 2) j ≤ ENNReal.ofReal (Real.exp (H * (a + ε / 2))) := by
      refine (mul_le_mul' le_rfl (hweight _ hHη)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h₂ : 2 * Real.exp (H * (a + L * η)) * (Real.exp (H * η ^ 2) * W) =
          Real.exp (Real.log (2 * W) + (H * (a + L * η) + H * η ^ 2)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
        ring
      rw [h₂]
      refine Real.exp_le_exp.2 ?_
      have h₃ : H * (L * η + η ^ 2) ≤ H * (ε / 4) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      linarith
    calc _ ≤ ENNReal.ofReal (Real.exp (H * (a + ε / 2))) ^ N := pow_le_pow_left h₁ N
      _ = _ := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
        congr 2
        ring
  -- the limit
  have hk₀ : 0 ≤ k := div_nonneg
    (mul_nonneg hr₁.le (sub_nonneg.2 (TiltedBound.speed_min X _))) hA₀.le
  have hak : a ≤ k := flatMean_le hm₁ hr₁.le hA₀
  have hkm : ((m:ℝ) - ⌈η * m⌉₊) * k ≤ m * (a + ε / 2) := by
    have h₁ := speed_le (X := X) (w := u / A) (L := (a + ε / 2) * (m * A)) (mul_pos hl hr₁)
      fun N _ => by
        obtain ⟨G, -, h₂, h₃, h₄⟩ := hN N 0 0 le_rfl
        have h₅ := mean_of_moment hκ.le (h₂.mono fun ω h => h 0 (by simp; positivity)) h₃ h₄
        rw [div_mul_eq_mul_div, div_le_iff₀ hM] at h₅
        refine le_of_mul_le_mul_left (a := H) ?_ (by linarith)
        calc _ ≤ _ := h₅
          _ = _ := by ring
    have h₂ : ((m:ℝ) - ⌈η * m⌉₊) * r * (X.speed (u / A) - X.speed 0) =
        ((m:ℝ) - ⌈η * m⌉₊) * k * A := by simp only [k]; field_simp
    rw [h₂] at h₁
    refine le_of_mul_le_mul_right (a := A) ?_ hA₀
    calc _ ≤ _ := h₁
      _ = _ := by ring
  have hkB : k ≤ 2 * B + 1 := by
    have h₁ : m / 2 * k ≤ ((m:ℝ) - ⌈η * m⌉₊) * k := mul_le_mul_of_nonneg_right (by linarith) hk₀
    have h₂ : m * (a + ε / 2) ≤ m * (B + 1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 ha).2]) hm₁.le
    have h₃ : m / 2 * k ≤ m / 2 * (2 * B + 1) := by linarith
    exact le_of_mul_le_mul_left h₃ (by positivity)
  have hηk : η * k ≤ ε / 64 := (mul_le_mul_of_nonneg_left hkB hη₀.le).trans hηB
  have hka : k ≤ a + ε := by
    have h₁ : (⌈η * m⌉₊ : ℝ) * k ≤ 2 * (η * m) * k := mul_le_mul_of_nonneg_right hg₁ hk₀
    have h₂ : 2 * (η * m) * k ≤ m * (ε / 32) := by
      have := mul_le_mul_of_nonneg_left hηk hm₁.le
      linarith
    refine le_of_mul_le_mul_left (a := (m:ℝ)) ?_ hm₁
    nlinarith
  refine ⟨⟨Ages.SpeedInputProof.score_int X 0 (m * r) (u / A) 0, sub_nonneg.2 hak, by linarith,
    hηk⟩, ?_⟩
  intro N e z _ he t
  have ht : t = N * (((m:ℝ) - ⌈η * m⌉₊) * r) := by simp only [t]; ring
  obtain ⟨G, hG, h₁, h₂, h₃⟩ := hN N e z he
  rw [← ht] at h₁ h₂ h₃
  have hexp : ∀ x : ℝ, H * x / (m * A) = H / (m * A) * x := fun x => by ring
  refine ⟨G, hG, h₁, ?_, ?_⟩
  · simp only [hexp]
    exact h₂
  · simp only [hexp]
    exact h₃

end TetrominoDeposition.Mix
