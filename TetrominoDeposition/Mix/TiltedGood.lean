/-
Le Chen. Towards L:mix-a38: on a good point the sum of the squared losses
is at most m^(2-δ) A², with δ chosen before the radius of the tilts. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.TiltedSquares
public import TetrominoDeposition.Mix.TiltedPath
public import TetrominoDeposition.Mix.TiltedTarget
import TetrominoDeposition.Shells.Tilted.Split

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.TiltedVariance

open Ages Graphical Cell
open Ages (Diagram)
open PathMotion (runs gain)
open Shells.Tilted (part power_choice)
open Shells.Dual (phi values)
open TiltedParts (Shape)

lemma phi_abs {v : ℝ → ℝ} {V C₁ θ₁ : ℝ} (h : Shape v V C₁ θ₁) (q : ℝ) :
    phi v |q| = phi v q := by
  have hk : ∀ p, Shells.Variables.kappa v (-p) = Shells.Variables.kappa v p := fun p => by
    rw [← h.even (-p), abs_neg, h.even]
  rcases abs_choice q with e | e
  · rw [e]
  · rw [e]
    unfold phi values
    congr 1
    ext a
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨-p, by simp only [hk]; ring⟩
    · rintro ⟨p, rfl⟩
      exact ⟨-p, by simp only [hk]; ring⟩

variable {S : Type*} [MeasurableSpace S] {X : Diagram S}

/-- The event of the grid prices each block. -/
lemma priced {ω : S} {r A c C E p F : ℝ} {m : ℕ}
    (hsym : ∀ q, phi X.speed |q| = phi X.speed q) (hω : ω ∈ gridCosts X 0 r A 0 c C E p m)
    (hr : 0 < r) {a n : ℕ} (hn : 0 < n) (han : a + n ≤ m) {B : ℝ} (hB : IsScale X (n * r) B)
    {x y : ℤ} (hx : |(x:ℝ)| ≤ m ^ 2 * A ^ 2) (hy : |(y:ℝ)| ≤ m ^ 2 * A ^ 2)
    (hF : E * B * Real.log m ^ p ≤ F) : Priced X ω (0 + a * r) (n * r) x y c C F := by
  obtain ⟨q, hq, h₁, h₂⟩ := hω a (a+n) (by omega) han (n * r) B x y (by push_cast; ring) hB
    (by simpa using hx) (by simpa using hy)
  have hh : 0 < (n:ℝ) * r := mul_pos (by exact_mod_cast hn) hr
  have e : part X.speed (n * r) ((y:ℝ) - x) =
      n * r * phi X.speed (((x:ℝ) - y) / (n * r)) := by
    rw [part, ← hsym (((x:ℝ) - y) / (n * r)), abs_div, abs_of_pos hh, abs_sub_comm]
  refine ⟨q, hq, ?_, ?_⟩
  · rw [e]; linarith
  · rw [e]; linarith

lemma log_le_power {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∃ N : ℝ, 0 < N ∧ ∀ m : ℕ, 1 ≤ m → Real.log m ^ p ≤ N * (m:ℝ) ^ ε := by
  refine ⟨(ε / p)⁻¹ ^ p, by positivity, fun m hm => ?_⟩
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h := Real.log_le_rpow_div (x := (m:ℝ)) (by positivity) (div_pos hε hp)
  calc Real.log m ^ p ≤ ((m:ℝ) ^ (ε / p) / (ε / p)) ^ p :=
        Real.rpow_le_rpow (Real.log_nonneg hm') h hp.le
    _ = _ := by
        rw [div_eq_inv_mul, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hp.ne']

theorem good_squares {c C C₁ θ₁ b p : ℝ} (hc : 0 < c) (hC : 0 < C) (hC₁ : 1 ≤ C₁)
    (hθ₁ : 0 < θ₁) (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 2) (hp : 0 < p) :
    ∃ δ L N : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < L ∧ 0 < N ∧
      ∀ {S : Type*} [MeasurableSpace S] (X : Diagram S) (V : ℝ), Shape X.speed V C₁ θ₁ → 0 < V →
      ∀ (ω : S) (ω' : ℕ → S) (r A R E K U P G u : ℝ) (m : ℕ),
        1 ≤ m → 0 < r → 0 < A → 1 ≤ R → 0 ≤ E → 0 ≤ P → 0 ≤ K → 0 ≤ U → |u| ≤ P →
        E * N * R ≤ G → 2 * (P * (K + U) + U) ≤ G → 2 * (K + U) ≤ m →
        2 * (K + U) * m * A ^ 2 ≤ V / 3 * r →
        (∀ n : ℕ, 0 < n → n ≤ m → ∃ B, IsScale X (n * r) B ∧ B ≤ R * (n:ℝ) ^ b * A) →
        (good (X.N ω) ∧ exactDepth (X.N ω)) →
        (∀ i < m, good (X.N (ω' i)) ∧ exactDepth (X.N (ω' i))) →
        ω ∈ paysTilted X 0 r A 0 1 P K m m → ω ∈ reachesTilted X 0 r A P U m m 0 →
        ω ∈ gridCosts X 0 r A 0 c C E p m → (∀ i < m, ω' i ∈ gridCosts X 0 r A 0 c C E p m) →
        (∀ i < m, ∀ j < m, j ≠ i → ∀ (l : List ℤ) (x y q : ℤ),
          runs X ω (j * r) ((j+1:ℕ) * r) l x y q → runs X (ω' i) (j * r) ((j+1:ℕ) * r) l x y q) →
        ∑ i ∈ Finset.range m, max 0 ((X.score 0 (m * r) (u / A) 0 ω - m * r * X.speed 0) -
            (X.score 0 (m * r) (u / A) 0 (ω' i) - m * r * X.speed 0)) ^ 2 ≤
          L * G ^ 2 * (m:ℝ) ^ (2 - δ) * A ^ 2 := by
  obtain ⟨θ, L, hθ, hL, hsq⟩ := squares hc hC hC₁ hθ₁
  obtain ⟨ε, δ, hε, hε₁, hδ, hδ₁, hpow⟩ := power_choice hθ hb
  obtain ⟨N, hN, hlog⟩ := log_le_power hp hε
  refine ⟨δ, 5 * L, N, hδ, hδ₁, by positivity, hN, ?_⟩
  intro S _ X V hV hV₀ ω ω' r A R E K U P G u m hm hr hA hR hE hP hK hU hu hG₁ hG₂ hKm hVr hB hω
    hω' hpay hreach hgrid hgrid' same
  have hx : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx₀ : (0:ℝ) < m := by linarith
  have hG : 0 ≤ G := le_trans (by positivity) hG₂
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (m:ℝ) ^ ε := ⟨_, rfl⟩
  have hY₁ : 1 ≤ Y := by rw [hY]; exact Real.one_le_rpow hx hε.le
  have hY₀ : 0 < Y := by linarith
  have hmb : 1 ≤ (m:ℝ) ^ b := Real.one_le_rpow hx hb₀
  have hlog₁ : Real.log m ^ p ≤ N * Y := by rw [hY]; exact hlog m hm
  have hlog₀ : 0 ≤ Real.log m ^ p := Real.rpow_nonneg (Real.log_nonneg hx) _
  obtain ⟨s, k, hsm, hparts, hbest, hZ, hmove, hcost⟩ :=
    good_path hω.1 hω.2 hr.le hA hu hpay hreach
  have hsite : ∀ i ≤ m, |(s i : ℝ)| ≤ m ^ 2 * A ^ 2 := by
    intro i hi
    have h₁ := hmove m i le_rfl hi
    rw [hsm, Int.cast_zero, sub_zero] at h₁
    refine h₁.trans ?_
    rw [pow_two (m:ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKm hx₀.le) (sq_nonneg A)
  -- the errors on a block and on one interval
  have err : ∀ (n : ℕ) (B : ℝ), 0 < n → n ≤ m → B ≤ R * (n:ℝ) ^ b * A →
      E * B * Real.log m ^ p ≤ G * (n:ℝ) ^ b * Y * A := by
    intro n B hn hnm hBn
    calc E * B * Real.log m ^ p ≤ E * (R * (n:ℝ) ^ b * A) * (N * Y) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hBn hE) hlog₁ hlog₀ (by positivity)
      _ = E * N * R * ((n:ℝ) ^ b * Y * A) := by ring
      _ ≤ G * ((n:ℝ) ^ b * Y * A) := mul_le_mul_of_nonneg_right hG₁ (by positivity)
      _ = _ := by ring
  have hprice : ∀ w, w ∈ gridCosts X 0 r A 0 c C E p m → ∀ a n, 0 < n → a + n ≤ m →
      Priced X w (0 + a * r) (n * r) (s a) (s (a+n)) c C (G * (n:ℝ) ^ b * Y * A) := by
    intro w hw a n hn han
    obtain ⟨B, hB₁, hB₂⟩ := hB n hn (by omega)
    exact priced (phi_abs hV) hw hr hn han hB₁ (hsite _ (by omega)) (hsite _ han)
      (err n B hn (by omega) hB₂)
  have hprice₁ : ∀ w, w ∈ gridCosts X 0 r A 0 c C E p m → ∀ i < m,
      Priced X w (0 + i * r) r (s i) (s (i+1)) c C (G * Y * A) := by
    intro w hw i hi
    have h₁ := hprice w hw i 1 one_pos hi
    rwa [Nat.cast_one, one_mul, Real.one_rpow, mul_one] at h₁
  have hblock : ∀ a n, 0 < n → a + n ≤ m →
      Priced X ω (0 + a * r) (n * r) (s a) (s (a+n)) c C (G * (m:ℝ) ^ b * Y * A) := by
    intro a n hn han
    obtain ⟨q, hq, h₁, h₂⟩ := hprice ω hgrid a n hn han
    have hnm : (n:ℝ) ^ b ≤ (m:ℝ) ^ b :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : n ≤ m)) hb₀
    have h₃ : G * (n:ℝ) ^ b * Y * A ≤ G * (m:ℝ) ^ b * Y * A := by gcongr
    exact ⟨q, hq, by linarith, by linarith⟩
  have h := hsq X V hV hV₀ ω ω' 0 r (G * Y * A) (G * (m:ℝ) ^ b * Y * A) (G * m * Y * A)
    (X.score 0 (m * r) (u / A) 0 ω - m * r * X.speed 0) (u / A) m s k
    (fun i => X.score 0 (m * r) (u / A) 0 (ω' i) - m * r * X.speed 0)
    hω.1 (fun i hi => (hω' i hi).1) le_rfl hr (by positivity)
    (by
      calc G * Y * A = G * 1 * Y * A := by ring
        _ ≤ _ := by gcongr)
    (by positivity) hparts hbest
    (fun i j hi hj => (hmove i j hi hj).trans hVr) hblock (hprice₁ ω hgrid)
    (fun i hi => hprice₁ _ (hgrid' i hi) i hi)
    (fun i hi j hj hij l x y q hl => by
      rw [zero_add, zero_add] at hl ⊢
      exact same i hi j hj hij l x y q hl)
    hZ.le
    (fun i hi l x j hl => by
      rw [hsm] at hl ⊢
      rw [Int.cast_zero, sub_zero]
      exact path_below (hω' i hi).1 (hω' i hi).2 (by positivity) (u / A) hl)
    (by
      refine hcost.trans ?_
      calc _ ≤ G * m * A := by gcongr
        _ = G * m * 1 * A := by ring
        _ ≤ _ := by gcongr)
  refine h.trans ?_
  have h₁ := mul_le_mul_of_nonneg_right (hpow L G hL.le hG m hx) (sq_nonneg A)
  rw [← hY] at h₁
  calc _ = L * (((m:ℝ) ^ (-θ) * (G * m * Y) + G * (m:ℝ) ^ b * Y) * (G * m * Y + m * (G * Y)) +
        m * (G * Y) ^ 2) * A ^ 2 := by ring
    _ ≤ _ := h₁

end TetrominoDeposition.Mix.TiltedVariance
