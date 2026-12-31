/-
Le Chen. Towards L:mix-a38: the sum of the squared losses when the
intervals are redrawn one at a time, on points where the cost bounds of the grid hold. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.TiltedCut
import TetrominoDeposition.Ages.SlabScore

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.TiltedVariance

open Ages Graphical Cell
open Ages (Diagram)
open PathMotion (runs gain gain_add)
open Shells.Tilted (block part positive_total decrease_squares block_one block_nil)
open TiltedParts (Shape largest_piece)

/-- Both cost bounds between two sites over (a, a + h], up to the error E. -/
def Priced {S : Type*} [MeasurableSpace S] (X : Diagram S) (ω : S) (a h : ℝ) (x y : ℤ)
    (c C E : ℝ) : Prop :=
  ∃ q : ℝ, X.HasScore a h 0 x y ω q ∧
    c * part X.speed h ((y:ℝ) - x) - E ≤ h * X.speed 0 - q ∧
    h * X.speed 0 - q ≤ C * part X.speed h ((y:ℝ) - x) + E

/-- The sum of the squared losses, constants first. The point ω' i has the clocks of ω outside the
interval i. The error is e on one interval and E on a block. -/
theorem squares {c C C₁ θ₁ : ℝ} (hc : 0 < c) (hC : 0 < C) (hC₁ : 1 ≤ C₁) (hθ₁ : 0 < θ₁) :
    ∃ θ K : ℝ, 0 < θ ∧ 0 < K ∧
      ∀ {S : Type*} [MeasurableSpace S] (X : Diagram S) (V : ℝ), Shape X.speed V C₁ θ₁ → 0 < V →
      ∀ (ω : S) (ω' : ℕ → S) (a₀ r e E T Z lam : ℝ) (m : ℕ) (s k : ℕ → ℤ) (Z' : ℕ → ℝ),
        good (X.N ω) → (∀ i < m, good (X.N (ω' i))) → 0 ≤ a₀ → 0 < r → 0 ≤ e → e ≤ E → 0 ≤ T →
        Parts X ω a₀ r m s k →
        (∀ (l : List ℤ) (j : ℤ), runs X ω a₀ (a₀ + m * r) l (s 0) (s m) j →
          j ≤ ∑ i ∈ Finset.range m, k i) →
        (∀ i j, i ≤ m → j ≤ m → |(s j : ℝ) - s i| ≤ V / 3 * r) →
        (∀ a n, 0 < n → a + n ≤ m →
          Priced X ω (a₀ + a * r) (n * r) (s a) (s (a+n)) c C E) →
        (∀ i < m, Priced X ω (a₀ + i * r) r (s i) (s (i+1)) c C e) →
        (∀ i < m, Priced X (ω' i) (a₀ + i * r) r (s i) (s (i+1)) c C e) →
        (∀ i < m, ∀ j < m, j ≠ i → ∀ (l : List ℤ) (x y q : ℤ),
          runs X ω (a₀ + j * r) (a₀ + (j+1:ℕ) * r) l x y q →
            runs X (ω' i) (a₀ + j * r) (a₀ + (j+1:ℕ) * r) l x y q) →
        Z ≤ lam * ((s 0 : ℝ) - s m) + gain X (m * r) (∑ i ∈ Finset.range m, k i) →
        (∀ i < m, ∀ (l : List ℤ) (x j : ℤ), runs X (ω' i) a₀ (a₀ + m * r) l x (s m) j →
          lam * ((x:ℝ) - s m) + gain X (m * r) j ≤ Z' i) →
        -gain X (m * r) (∑ i ∈ Finset.range m, k i) ≤ T →
        ∑ i ∈ Finset.range m, max 0 (Z - Z' i) ^ 2 ≤
          K * (((m:ℝ) ^ (-θ) * T + E) * (T + m * e) + m * e ^ 2) := by
  obtain ⟨G, θ, hG, hθ, hlarge⟩ := largest_piece (C₁ := C₁) (θ₁ := θ₁) hc hC hC₁ hθ₁
  obtain ⟨A, hAd⟩ : ∃ A : ℝ, A = C / c + 2 := ⟨_, rfl⟩
  have hA : 0 < A := by rw [hAd]; positivity
  refine ⟨θ, 2 * A ^ 2 * max G 1, hθ, by positivity, ?_⟩
  intro S _ X V hV hV0 ω ω' a₀ r e E T Z lam m s k Z' hn hn' ha₀ hr he heE hT hP ho hs hb hone
    hone' same hZ hZ' htot
  have hE := he.trans heE
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℝ, κ = fun i => -gain X r (k i) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, d = fun i => (s (i+1) : ℝ) - s i := ⟨_, rfl⟩
  have hdb : ∀ a n, block d a n = s (a+n) - s a := fun a n => by rw [hd, move_block]
  have hpart₀ : part X.speed (((0:ℕ):ℝ) * r) 0 = 0 := by simp [part]
  -- a block is priced
  have price : ∀ (a n : ℕ) (h E' : ℝ), h = n * r → a + n ≤ m →
      Priced X ω (a₀ + a * r) h (s a) (s (a+n)) c C E' →
      c * part X.speed h (block d a n) - E' ≤ block κ a n ∧
        block κ a n ≤ C * part X.speed h (block d a n) + E' := by
    rintro a n _ E' rfl han ⟨q, hq, h₁, h₂⟩
    have hh : 0 ≤ (n:ℝ) * r := by positivity
    obtain ⟨cs, j, hj, hqj, hmax⟩ := score_runs X hn (by positivity) hh hq
    have e₁ : a₀ + a * r + n * r = a₀ + (a+n:ℕ) * r := by push_cast; ring
    rw [e₁] at hj hmax
    obtain ⟨l, hl⟩ := hP.join hr.le a n han
    have e₂ : j = ∑ i ∈ Finset.range n, k (a+i) :=
      le_antisymm (hP.best hr.le ho han hj) (hmax _ _ hl)
    have e₃ : block κ a n = n * r * X.speed 0 - q := by
      rw [hκ, cost_block, ← e₂, hqj, gain]; ring
    rw [e₃, hdb]
    exact ⟨h₁, h₂⟩
  have hbd : ∀ a n, a + n ≤ m → |block d a n| ≤ V / 3 * (n * r) := by
    intro a n han
    rcases Nat.eq_zero_or_pos n with rfl | hn₀
    · simp [block_nil]
    · have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn₀
      rw [hdb]
      refine (hs a (a+n) (by omega) han).trans ?_
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr.le h₁) (by positivity)
  have htot' : block κ 0 m ≤ T := by
    rw [hκ, cost_block]
    simpa only [zero_add] using htot
  have hbig := hlarge X.speed V hV hV0 m r E T κ d hr hE hT hbd
    (fun a n han => by
      rcases Nat.eq_zero_or_pos n with rfl | hn₀
      · rw [block_nil, block_nil, hpart₀]; linarith
      · exact (price a n _ E rfl han (hb a n hn₀ han)).1)
    (fun a n han => by
      rcases Nat.eq_zero_or_pos n with rfl | hn₀
      · rw [block_nil, block_nil, hpart₀]; linarith
      · exact (price a n _ E rfl han (hb a n hn₀ han)).2) htot'
  have one : ∀ i < m, 0 ≤ part X.speed r (d i) ∧ c * part X.speed r (d i) - e ≤ κ i := by
    intro i hi
    have h₁ := (price i 1 r e (by simp) hi (hone i hi)).1
    rw [block_one, block_one] at h₁
    refine ⟨hV.part_nonneg hr.le hV0.le ?_, h₁⟩
    have := hbd i 1 hi
    rwa [block_one, Nat.cast_one, one_mul] at this
  have hdec : ∀ i < m, Z - Z' i ≤ A * (max 0 (κ i) + e) := by
    intro i hi
    obtain ⟨q, hq, -, h₂⟩ := hone' i hi
    obtain ⟨cs, j, hj, hqj, -⟩ := score_runs X (hn' i hi) (by positivity) hr.le hq
    have e₁ : a₀ + i * r + r = a₀ + (i+1:ℕ) * r := by push_cast; ring
    rw [e₁] at hj
    obtain ⟨l, hl⟩ := hP.replace hr.le hi (same i hi) hj
    have h₃ := hZ' i hi _ _ _ hl
    have h₄ : gain X (m * r) (∑ i ∈ Finset.range m, k i - k i + j) =
        gain X (m * r) (∑ i ∈ Finset.range m, k i) + κ i - (r * X.speed 0 - q) := by
      rw [hκ, hqj]; simp only [gain]; push_cast; ring
    have h₅ : Z - Z' i ≤ C * part X.speed r (d i) + e - κ i := by
      rw [h₄] at h₃
      have : d i = (s (i+1) : ℝ) - s i := by rw [hd]
      rw [this]
      linarith
    obtain ⟨h₇, h₈⟩ := one i hi
    have h₉ : part X.speed r (d i) ≤ (max 0 (κ i) + e) / c := by
      rw [le_div_iff₀ hc]
      linarith [le_max_right 0 (κ i)]
    have h₁₀ : C * part X.speed r (d i) ≤ C / c * (max 0 (κ i) + e) := by
      calc _ ≤ C * ((max 0 (κ i) + e) / c) := mul_le_mul_of_nonneg_left h₉ hC.le
        _ = _ := by ring
    have h₁₁ : -e ≤ κ i := by linarith [mul_nonneg hc.le h₇]
    have h₁₂ : 0 ≤ max 0 (κ i) := le_max_left _ _
    rw [hAd]
    linarith
  have hmθ : 0 ≤ (m:ℝ) ^ (-θ) := by positivity
  have hS := decrease_squares (L := G * ((m:ℝ) ^ (-θ) * T + E)) hA.le he (by positivity)
    (fun i hi => by linarith [one i hi, mul_nonneg hc.le (one i hi).1]) htot' hbig hdec
  refine hS.trans ?_
  have h₁ : G * ((m:ℝ) ^ (-θ) * T + E) * (T + m * e) + m * e ^ 2 ≤
      max G 1 * (((m:ℝ) ^ (-θ) * T + E) * (T + m * e) + m * e ^ 2) := by
    calc _ ≤ max G 1 * (((m:ℝ) ^ (-θ) * T + E) * (T + m * e)) + max G 1 * (m * e ^ 2) := by
          refine add_le_add ?_ (le_mul_of_one_le_left (by positivity) (le_max_right _ _))
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = _ := by ring
  calc _ ≤ 2 * A ^ 2 * (max G 1 * (((m:ℝ) ^ (-θ) * T + E) * (T + m * e) + m * e ^ 2)) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by ring

end TetrominoDeposition.Mix.TiltedVariance
