/-
Le Chen. T:sh-order, SQ3 unit W2. The time and the radius of the confinement, and one confined
flat block. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Adjacent.Scale
public import TetrominoDeposition.Sh.Adjacent.Norm
public import TetrominoDeposition.Sh.Adjacent.Compare

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Sh.Adjacent

open Graphical Endgame
open Transfer (flatField)

universe u

/-- The time of the comparison is late, and the radius l√m/8 exceeds its width by a power. -/
lemma time_radius {g b : ℝ → ℝ} (hI : AnchorInverse g b)
    (hg : ∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ ∀ t, t₀ ≤ t → c * t ^ a ≤ b t) (K : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ T : ℝ, ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ l : ℕ, 1 ≤ l →
      l ≤ m ^ K → ∃ S r : ℕ, 1 ≤ S ∧ T ≤ S ∧ (l : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 4) ≤ b S ^ 2 ∧
        (r : ℝ) ≤ l * √(m : ℝ) / 8 ∧ 1 / 32 * (S : ℝ) ^ ε * b S ^ 2 ≤ r ∧
        (S : ℝ) ^ (-1 : ℝ) ≤ (m : ℝ) ^ (-(1 : ℝ) / 8) := by
  obtain ⟨q, m₁, hm₁, htime⟩ :=
    Cell.SquareBlocksProof.time_choice (scale_props hI) hg K 0
  refine ⟨1 / (4 * (q + 1)), by positivity, fun T => ?_⟩
  have root (e : ℝ) (he : 0 < e) : Tendsto (fun m : ℕ => (m : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨m₂, h₂⟩ := eventually_atTop.1 (((root (1 / 4) (by norm_num)).eventually_ge_atTop
    (max 4 (b 1 ^ 2 * T))).and ((root (1 / 8) (by norm_num)).eventually_ge_atTop (b 1 ^ 2)))
  refine ⟨max m₁ m₂, hm₁.trans (le_max_left _ _), fun m hm l hl hlm => ?_⟩
  obtain ⟨S, hS, -, hw, hw', hq⟩ := htime m ((le_max_left _ _).trans hm) l hl hlm
  obtain ⟨h4, h8⟩ := h₂ m ((le_max_right _ _).trans hm)
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm₁.trans ((le_max_left _ _).trans hm)
  have m0 : (0 : ℝ) < m := by linarith
  have l1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have S1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have S0 : (0 : ℝ) < S := by linarith
  have b1 : 0 < b 1 ^ 2 := by have := (hI.1 1 one_pos).1; positivity
  set M := (m : ℝ) ^ ((1 : ℝ) / 4) with hM
  have M4 : 4 ≤ M := (le_max_left _ _).trans h4
  have sq : √(m : ℝ) = M ^ 2 := by
    rw [hM, ← Real.rpow_natCast, ← Real.rpow_mul m0.le, Real.sqrt_eq_rpow]; norm_num
  have eM : M = (m : ℝ) ^ ((1 : ℝ) / 8) * (m : ℝ) ^ ((1 : ℝ) / 8) := by
    rw [hM, ← Real.rpow_add m0]; norm_num
  have late : M ≤ b 1 ^ 2 * S := by
    have h := pow_le_pow_left₀ (hI.1 S S0).1.le (root_bound hI S1) 2
    rw [mul_pow, Real.sq_sqrt S0.le] at h
    nlinarith
  have rl := Nat.lt_floor_add_one ((l : ℝ) * √(m : ℝ) / 8)
  refine ⟨S, ⌊(l : ℝ) * √(m : ℝ) / 8⌋₊, hS, ?_, hw, Nat.floor_le (by positivity), ?_, ?_⟩
  · exact le_of_mul_le_mul_left (((le_max_right _ _).trans h4).trans late) b1
  · have h : (S : ℝ) ^ (1 / (4 * ((q : ℝ) + 1))) ≤ M := by
      have a : (S : ℝ) ≤ (m : ℝ) ^ (q : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hq
      refine (Real.rpow_le_rpow S0.le a (by positivity)).trans ?_
      rw [← Real.rpow_mul m0.le]
      refine Real.rpow_le_rpow_of_exponent_le m1 ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have k : 1 / 32 * (S : ℝ) ^ (1 / (4 * ((q : ℝ) + 1))) * b S ^ 2 ≤ 1 / 32 * M * (2 * (l * M)) :=
      mul_le_mul (by linarith) hw' (sq_nonneg _) (by positivity)
    rw [sq] at rl ⊢
    have : 16 ≤ (l : ℝ) * M ^ 2 := by nlinarith
    nlinarith
  · rw [neg_div, Real.rpow_neg S0.le, Real.rpow_one, Real.rpow_neg m0.le]
    have p : 0 < (m : ℝ) ^ ((1 : ℝ) / 8) := by positivity
    refine inv_anti₀ p ?_
    rw [eM] at late
    have : (m : ℝ) ^ ((1 : ℝ) / 8) * (m : ℝ) ^ ((1 : ℝ) / 8) ≤ (m : ℝ) ^ ((1 : ℝ) / 8) * S :=
      late.trans (mul_le_mul_of_nonneg_right h8 S0.le)
    exact le_of_mul_le_mul_left this p

lemma small_loss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → ℝ} {K₁ K₈ K w e : ℝ}
    (h1 : Moment P G 1 K₁ w) (h8 : Moment P G ((8 : ℕ) : ℝ) K₈ w) (hK1 : 0 < K₁) (hK8 : 0 < K₈)
    (w0 : 0 ≤ w) (w1 : w ≤ 1) (we : w ≤ e) (hK : K₈ ≤ K) : Small P G (K₁ * e) K := by
  obtain ⟨m, i1, l1⟩ := h1
  obtain ⟨-, i8, l8⟩ := h8
  simp only [Real.rpow_one] at i1 l1
  simp only [Real.rpow_natCast] at i8 l8
  refine ⟨m, (integrable_norm_iff m.aestronglyMeasurable).1 i1,
    l1.trans (mul_le_mul_of_nonneg_left we hK1.le), i8, l8.trans ?_⟩
  exact (mul_le_of_le_one_right hK8.le (pow_le_one₀ w0 w1)).trans hK

/-- The confined block at y. -/
def boxBlock {Ω : Type*} (N : Ω → Counts) (r : ℕ) (t : Time) (l : ℕ) (y : ℤ) (ω : Ω) : ℝ :=
  (boxField N r t (y + l) ω - boxField N r t y ω) / √(l : ℝ)

theorem confined_block {g b : ℝ → ℝ} {F : ℝ → ℝ} {C c t₀ : ℝ} (hI : AnchorInverse g b)
    (hg : ∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ ∀ t, t₀ ≤ t → c * t ^ a ≤ b t)
    (hF : AnchorFlatMoments.{u} F) (hC : 0 < C) (hc : 0 < c)
    (hT : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → AnchorInverseTails P N (g 0) b C c t₀) (t₁ : ℝ) (K : ℕ) :
    ∃ (D : ℝ) (m₀ : ℕ), 0 < D ∧ 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ l : ℕ, 1 ≤ l → l ≤ m ^ K →
      ∃ S r : ℕ, 1 ≤ S ∧ t₁ ≤ S ∧ (l : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 4) ≤ b S ^ 2 ∧
        (r : ℝ) ≤ l * √(m : ℝ) / 8 ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N → ∀ y : ℤ,
          let V := flatBlock N S l y
          let Y := boxBlock N r S l y
          AEMeasurable Y P ∧ MemLp (fun ω => V ω ^ 2 - Y ω ^ 2) 2 P ∧
          (∫ ω, (V ω ^ 2 - Y ω ^ 2) ^ 2 ∂P) ≤ D * (m : ℝ) ^ (-(1 : ℝ) / 28) ∧
          Integrable (fun ω => Y ω ^ 4) P ∧ (∫ ω, Y ω ^ 4 ∂P) ≤ D := by
  obtain ⟨ε, he, time⟩ := time_radius hI hg K
  obtain ⟨T, -, hb⟩ := slab_scale hI
  have hb := hb (max t₀ T) (le_max_right _ _)
  obtain ⟨K₁, s₁, k1, h1⟩ := confined_loss.{u} (v := g 0) one_le_two hC hc hb
    (show (0 : ℝ) < 1 / 32 by norm_num) he (le_refl (1 : ℝ))
  obtain ⟨K₈, s₈, k8, h8⟩ := confined_loss.{u} (v := g 0) one_le_two hC hc hb
    (show (0 : ℝ) < 1 / 32 by norm_num) he (show (1 : ℝ) ≤ ((8 : ℕ) : ℝ) by norm_num)
  obtain ⟨m₀, hm₀, time⟩ := time (max t₁ (max s₁ s₈))
  set A := max (max (F (8 : ℕ) ^ ((8 : ℕ) : ℝ)) K₈) 1 with hA
  have a1 : F (8 : ℕ) ^ ((8 : ℕ) : ℝ) ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have a2 : K₈ ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have a3 : 1 ≤ A := le_max_right _ _
  set D₁ := (2 * K₁) ^ ((2 : ℝ) / 7) * (256 * (256 * (256 * A))) with hD
  have d1 : 0 < D₁ := by positivity
  refine ⟨D₁ + (1 + 256 * (256 * A)), m₀, by positivity, hm₀, fun m hm l hl hlm => ?_⟩
  obtain ⟨S, r, hS, hST, hw, hr, hr', hinv⟩ := time m hm l hl hlm
  refine ⟨S, r, hS, (le_max_left _ _).trans hST, hw, hr, ?_⟩
  intro Ω _ P _ N hN y V Y
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm₀.trans hm
  have m0 : (0 : ℝ) < m := by linarith
  have S0 : (0 : ℝ) < S := by exact_mod_cast hS
  have S0' : (0 : Time) < S := by exact_mod_cast hS
  have t := slab_tails (le_max_left t₀ T) (hT Ω P N hN)
  have s1 : s₁ ≤ S := (le_max_left _ _).trans ((le_max_right _ _).trans hST)
  have s8 : s₈ ≤ S := (le_max_right _ _).trans ((le_max_right _ _).trans hST)
  have pB := (hI.1 S S0).1
  have w1 : (S : ℝ) ^ (-1 : ℝ) ≤ 1 :=
    hinv.trans (Real.rpow_le_one_of_one_le_of_nonpos m1 (by norm_num))
  have loss (z : ℤ) : Small P (fun ω => flatField N S ω z - boxField N r S z ω)
      (K₁ * (m : ℝ) ^ (-(1 : ℝ) / 8)) A :=
    small_loss (h1 Ω P N hN t S s1 pB z r hr') (h8 Ω P N hN t S s8 pB z r hr') k1 k8
      (by positivity) w1 hinv a2
  obtain ⟨f1, f2⟩ := flat_block hF hN S0' hl y
  have mV : AEMeasurable V P := by
    have h := fun i : ℤ => (measurable_pi_apply i).comp (Transfer.measurable_flat hN.1 (S : Time))
    exact (((h (y + l)).sub (h y)).div_const _).aemeasurable
  obtain ⟨g1, g2, g3, g4, g5⟩ := near_squares (Y := Y)
    (Real.one_le_sqrt.2 (by exact_mod_cast hl : (1 : ℝ) ≤ l)) (by positivity) a3 mV f1
    (f2.trans a1) (loss (y + l)) (loss y) fun ω => by
      simp only [V, Y, flatBlock, boxBlock]; ring
  have p : 0 ≤ (m : ℝ) ^ (-(1 : ℝ) / 28) := by positivity
  have q : 0 ≤ 1 + 256 * (256 * A) := by positivity
  refine ⟨g1, g2, g3.trans ?_, g4, g5.trans (by linarith)⟩
  rw [← mul_assoc 2, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul m0.le,
    show -(1 : ℝ) / 8 * (2 / 7) = -(1 : ℝ) / 28 by norm_num]
  calc _ = D₁ * (m : ℝ) ^ (-(1 : ℝ) / 28) := by rw [hD]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) p

end TetrominoDeposition.Sh.Adjacent
