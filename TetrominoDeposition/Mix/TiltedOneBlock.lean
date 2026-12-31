/-
Le Chen. Towards L:mix-tilt: the exponential moment of one block with the
output in one cell. The constants B and L come before the share η and the parameter H, and
these before the number m of intervals. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.TiltedMeans
public import TetrominoDeposition.Mix.TiltedTarget
import TetrominoDeposition.Mix.TiltedTail
import TetrominoDeposition.Shells.Tilted.BinMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix.TiltedMean

open Ages (Diagram)
open Graphical Cell

universe v

/-- The share given up is between η m and 2 η m. -/
lemma share_bounds {η : ℝ} (hη₁ : η ≤ 1 / 4) {m : ℕ} (hm : 1 ≤ η * m) :
    1 ≤ ⌈η * m⌉₊ ∧ η * m ≤ ⌈η * m⌉₊ ∧ (⌈η * m⌉₊ : ℝ) ≤ 2 * (η * m) ∧
      (⌈η * m⌉₊ : ℝ) ≤ m / 2 := by
  have hg₀ : η * m ≤ ⌈η * m⌉₊ := Nat.le_ceil _
  have hg₁ : (⌈η * m⌉₊ : ℝ) < η * m + 1 := Nat.ceil_lt_add_one (by linarith)
  have hm₀ : (0:ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨by exact_mod_cast hm.trans hg₀, hg₀, by linarith, ?_⟩
  nlinarith

theorem one_block (hT : UniformCostTilted.{v}) (hJ : UniformLongJoins.{v})
    (hV : UniformTiltedVariance.{v}) {P : ℝ} (hP : 0 ≤ P) :
    ∃ B L : ℝ, 0 < B ∧ 0 < L ∧ ∀ η H : ℝ, 0 < η → η ≤ 1 / 4 → 1 ≤ H →
      ∃ (m₀ : ℕ) (r₀ : ℕ → ℝ), (∀ m, 1 ≤ r₀ m) ∧
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (m : ℕ) (r A u : ℝ), m₀ ≤ m →
          r₀ m ≤ r → IsScale X r A → |u| ≤ P → 1 ≤ η * m ∧ |flatMean X m r A u| ≤ B ∧
            CellBound X (u / A) (η / A) (η * m * A ^ 2) (H / (m * A)) (((m:ℝ) - ⌈η * m⌉₊) * r)
              (ENNReal.ofReal (2 * Real.exp (H * (flatMean X m r A u + L * η)))) := by
  obtain ⟨cj, ν, hcj, hν, -, hJ⟩ := hJ
  obtain ⟨Cj, rj, hCj, hrj, hJ⟩ := hJ 1 le_rfl
  obtain ⟨δ, hδ, hV⟩ := hV
  obtain ⟨Cv, rv, hCv, hrv, hV⟩ := hV (P + 1) (by linarith)
  obtain ⟨U, tu, hU, -, htail⟩ := high_tail hT hP
  obtain ⟨H₀, tf, hH₀, -, hfour⟩ := TiltedVariance.tilted_fourth hT (by linarith : 0 ≤ P + 1)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 + H₀ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * (P + 1) + Cj := ⟨_, rfl⟩
  have hB₀ : 0 < B := by linarith
  have hQ₀ : 0 < Q := by linarith
  have hU₀ : 0 < U := by linarith
  refine ⟨B, 2 * B + 1 + 2 * Q, hB₀, by positivity, fun η H hη hη₁ hH => ?_⟩
  have hH₁ : 0 < H := by linarith
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = (1 - Real.exp (-H))⁻¹ := ⟨_, rfl⟩
  have hI₀ : 0 < I := by
    have : Real.exp (-H) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    rw [hI]; exact inv_pos.mpr (by linarith)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.exp (-(H * B)) / (Real.exp (H * (U + 1)) * (5 + I)) :=
    ⟨_, rfl⟩
  have hq₀ : 0 < q := by rw [hq]; positivity
  obtain ⟨m₀, hm₀⟩ := Shells.Tilted.small_errors (C := max Cj Cv) hcj hν
    (lt_max_of_lt_right hCv) hδ hU₀ hη hq₀ H
  refine ⟨m₀, fun m => max (max rj (rv m)) (max tu tf),
    fun m => hrj.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro S _ X m r A u hm hr hA hu
  have hr₁ : rj ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hr
  have hr₂ : rv m ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hr
  have hr₃ : tu ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hr₄ : tf ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := hm₀ m hm
  obtain ⟨hg, hg₀, hg₁, hg₂⟩ := share_bounds hη₁ e₁
  obtain ⟨g, hgd⟩ : ∃ g : ℕ, g = ⌈η * m⌉₊ := ⟨_, rfl⟩
  rw [← hgd] at hg hg₀ hg₁ hg₂ e₃ ⊢
  have hr₀ : 0 < r := by linarith
  have hA₁ : 1 ≤ A := hA.1
  have hA₀ : 0 < A := by linarith
  have hm₂ : (0:ℝ) < m := by
    by_contra h
    have : (m:ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg m)
    rw [this, mul_zero] at e₁
    linarith
  have hm₁ : 1 ≤ m := by exact_mod_cast hm₂
  have hM : 0 < m * A := by positivity
  have hbound : ∀ v : ℝ, |v| ≤ P + 1 → |flatMean X m r A v| ≤ B := fun v hv => by
    obtain ⟨-, h₁, h₂⟩ := hfour S X m r A v hm₁ hr₄ hA hv
    rw [hB]
    exact flatMean_bound hM h₁ h₂
  have ha := hbound u (by linarith)
  refine ⟨e₁, ha, ?_⟩
  obtain ⟨a, had⟩ : ∃ a : ℝ, a = flatMean X m r A u := ⟨_, rfl⟩
  rw [← had] at ha ⊢
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = a + (2 * B + 1 + 2 * Q) * η := ⟨_, rfl⟩
  -- a high value of the scores at u ± η
  have hs : ∀ e : ℝ, ∀ (y : ℤ) (σ : ℝ), |σ| = η →
      X.law.real {ω | A * (m * b₀ - (2 * (P + 1) + Cj) * g) <
        X.score e (((m:ℝ) - g + g) * r) ((u + σ) / A) y ω - ((m:ℝ) - g + g) * r * X.speed 0} ≤
          q := by
    intro e y σ hσ
    have hv : |u + σ| ≤ P + 1 := (abs_add_le _ _).trans (by linarith)
    obtain ⟨h₁, h₂⟩ := hV S X m r A (u + σ) hm₁ hr₂ hA hv
    have h₃ := flatMean_move (X := X) (u := u) (B := B) hM (by positivity) hσ (by linarith)
      fun s hs => hbound _ ((abs_add_le _ _).trans (by linarith))
    rw [← had] at h₃
    rw [sub_add_cancel]
    refine (measureReal_mono fun ω hω => ?_).trans ((flat_dev hM hη h₁ h₂ e y).trans
      (le_trans ?_ e₄))
    · have hω' : A * (m * b₀ - (2 * (P + 1) + Cj) * g) <
        X.score e (m * r) ((u + σ) / A) y ω - m * r * X.speed 0 := hω
      refine lt_of_le_of_lt ?_ hω'
      have h₄ : Q * g ≤ Q * (2 * (η * m)) := mul_le_mul_of_nonneg_left hg₁ hQ₀.le
      have h₅ : m * (flatMean X m r A (u + σ) + η) ≤ m * b₀ - Q * g := by
        have h₆ := mul_le_mul_of_nonneg_left h₃ hm₂.le
        rw [hb₀]
        linarith
      rw [← hQ]
      calc _ = A * (m * (flatMean X m r A (u + σ) + η)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₅ hA₀.le
    · gcongr
      exact le_max_right _ _
  have hl₀ : (0:ℝ) ≤ (m:ℝ) - g := by linarith
  have h₀ : ∀ e z : ℝ, 0 ≤ e → X.law.real (high X (u / A) (η / A) (η * m * A ^ 2) (m * A) e
      (((m:ℝ) - g) * r) z b₀) ≤ 5 * q := by
    intro e z he
    have h₁ := high_joined (X := X) (u := u) (z := z) (b₀ := b₀) (g := g) (l := (m:ℝ) - g)
      (c := η * m * A ^ 2) (η := η)
      (β := Cj * Real.exp (-(cj * (g:ℝ) ^ ν))) he hr₀.le hl₀ hg hm₂ hA₁ hu hη.le (by linarith)
      (mul_le_mul_of_nonneg_right hg₀ (sq_nonneg A))
      (fun f z₁ z₂ hf hz => hJ S X r A g f z₁ z₂ hr₁ (by exact_mod_cast hg) hA hf
        (by rwa [one_mul])) (hs e)
    have h₂ : g * (Cj * Real.exp (-(cj * (g:ℝ) ^ ν))) ≤ q := by
      refine le_trans ?_ e₃
      gcongr
      exact le_max_left _ _
    linarith
  -- the tail
  obtain ⟨C₅, hC₅⟩ : ∃ C₅ : ℝ, C₅ = Real.exp (-(m / (2 * U))) := ⟨_, rfl⟩
  have hC₅₀ : 0 < C₅ := by rw [hC₅]; exact Real.exp_pos _
  have hC₅q : C₅ ≤ q := by
    refine le_trans ?_ e₅
    rw [← hC₅]
    exact le_mul_of_one_le_left hC₅₀.le hU
  have hmU : 2 * H ≤ m / (2 * U) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h₁ : ∀ e z : ℝ, 0 ≤ e → ∀ n : ℕ, X.law.real (high X (u / A) (η / A) (η * m * A ^ 2)
      (m * A) e (((m:ℝ) - g) * r) z (U + (n+1))) ≤ C₅ * Real.exp (-(2 * H * (n+1))) := by
    intro e z he n
    have hn : (1:ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have h₂ : m * ((n:ℝ) + 1) / U = m / (2 * U) * (n+1) + m / (2 * U) * (n+1) := by
      field_simp
      ring
    have h₃ : m / (2 * U) + 2 * H * (n+1) ≤ m * ((n:ℝ) + 1) / U := by
      rw [h₂]
      exact add_le_add (le_mul_of_one_le_right (by positivity) hn)
        (mul_le_mul_of_nonneg_right hmU (by linarith))
    have h₄ := htail S X r A u ((m:ℝ) - g) m η e z (m * (n+1) / U) hr₃ hA hu (by linarith)
      (by linarith [(Nat.cast_nonneg g : (0:ℝ) ≤ g)]) hη.le (by linarith) (by nlinarith) he
      (by nlinarith)
    have h₅ : U + U * (m * ((n:ℝ) + 1) / U) / m = U + (n+1) := by field_simp
    rw [h₅] at h₄
    refine h₄.trans ?_
    rw [hC₅, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have key := cell_bound X hM (mul_nonneg hl₀ hr₀.le) hH₁ hC₅₀ h₀ h₁
  intro e z he
  obtain ⟨V, k₁, k₂, k₃, k₄⟩ := key e z he
  refine ⟨V, k₁, k₂, k₃.trans (ENNReal.ofReal_le_ofReal ?_), k₄⟩
  have h₂ : Real.exp (H * (U + 1)) * (5 * q + C₅ * I) ≤ Real.exp (H * b₀) := by
    have h₃ : 5 * q + C₅ * I ≤ q * (5 + I) := by
      have := mul_le_mul_of_nonneg_right hC₅q hI₀.le
      linarith
    refine (mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le).trans ?_
    have h₄ : Real.exp (H * (U + 1)) * (q * (5 + I)) = Real.exp (-(H * B)) := by
      rw [hq]; field_simp
    rw [h₄]
    refine Real.exp_le_exp.2 ?_
    have h₅ : 0 ≤ (2 * B + 1 + 2 * Q) * η := by positivity
    have h₆ : -B ≤ b₀ := by rw [hb₀]; linarith [(abs_le.1 ha).1]
    nlinarith
  rw [← hI, ← hb₀]
  linarith

end TetrominoDeposition.Mix.TiltedMean
