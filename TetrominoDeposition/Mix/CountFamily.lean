/-
Le Chen. The failed tests of a family at all near sites of one source,
weighted with a power of the number of near sites. Tests of small radius need that paths are
calm at their own centre on the ages above the cut; these displacement tests have a large
radius and form a family of the same kind. Book, Chapter 19, L:mix-count with E:mix-22.
-/
module

public import TetrominoDeposition.Mix.CountFail

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell (ClockField clocksOf)
open Cell.SpatialTest Cell.BoxRedraw Cell.Competition

/-- The cost of a family of tests about all near sites, where the test (L,a) counts on the
fields of Q only. The constants depend on the numbers of the family, on the power j and on the
bound B (2^L)^e of the number U. -/
def FamilyCost.{v} (om ρ K c₀ : ℝ) (n j e : ℕ) (B A D c : ℝ) : Prop :=
  ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T r r₁ : Time) (y : ℤ) (h U : ℝ)
    (ι : Type) (I : ℕ → Finset ι) (x : ι → ℤ) (v : ι → Time) (G Q : ℕ → ι → ℤ → Set ClockField),
    r ≤ T → r₁ ≤ T → (∀ L, ∀ a ∈ I L, ρ * h ≤ 2 ^ L ∧ U ≤ B * (2 ^ L) ^ e) →
    (∀ L, ((I L).card : ℝ) ≤ K * (2 ^ L) ^ n) →
    (∀ L a i, IsLocal (strip (closeSites i ((2 ^ L : Time) : ℝ))
      (X.physical (r₁ - v a - 2 ^ L : Time)) (X.physical (r₁ - v a : Time))) (G L a i)) →
    (∀ L, ∀ a ∈ I L, ∀ i, X.law.real {ω | clocksOf X.N X.B ω ∈ G L a i} ≤
      K * Real.exp (-c₀ * (2:ℝ) ^ ((L:ℝ) * (1 - om)))) →
    (∀ L a i, MeasurableSet (Q L a i)) →
    (∀ L, ∀ a ∈ I L, ∀ i, ∀ᵐ ω ∂X.law, clocksOf X.N X.B ω ∈ Q L a i → ∀ J, r ≤ r₁ - v a →
      2 * ((levelRad L J : Time) : ℝ) < ((r₁ - v a : Time) : ℝ) - r →
      RedrawTest U r (r₁ - v a) (sitesIn (i + x a) ((levelRad L J : Time) + 1))
        (eClocks X ω) (sNoise X ω)) →
    ∑' L, ∑ a ∈ I L, ∑' i : ℤ, ∫⁻ ω, (G L a (i + x a) ∩ Q L a i).indicator
        (winWeight X T r y h 0 0 j i) (clocksOf X.N X.B ω) ∂X.law ≤
      Cell.FixedCount.tail (winnerMoment X T r y (j+1)) A D c (1 - om) h

universe v

/-- The price of one level after the factor of the weights is paid. -/
lemma pay_factor {c M Y f : ℝ} (hM : f * Real.exp (-(c/2) * Y) ≤ M) :
    f * Real.exp (-c * Y) ≤ M * Real.exp (-(c/2) * Y) := by
  have e : Real.exp (-c * Y) = Real.exp (-(c/2) * Y) * Real.exp (-(c/2) * Y) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hM (Real.exp_nonneg _)

theorem family_cost (hL : LevelTests.{v}) {om : ℝ} (h0 : 0 < om) (h1 : om < 1) {ρ K c₀ : ℝ}
    (n j e : ℕ) (hρ : 0 < ρ) (hK : 0 ≤ K) (hc₀ : 0 < c₀) (he : 1 ≤ e) {B : ℝ} (hB : 1 ≤ B) :
    ∃ A D c : ℝ, 1 ≤ A ∧ 1 ≤ D ∧ 0 < c ∧ FamilyCost.{v} om ρ K c₀ n j e B A D c := by
  obtain ⟨C,c,Dl,hC,hc,hD,body⟩ := calm_levels hL h0 h1
  have hs : 0 < 1 - om := by linarith
  set m := e * (j+1) with hm
  obtain ⟨M₁,hM₁,paid₁⟩ := radius_paid hs (half_pos hc₀) m
  obtain ⟨M₂,hM₂,paid₂⟩ := radius_paid hs (half_pos hc) m
  set W : ℝ := (145 * B) ^ (j+1) with hW
  have hW1 : 1 ≤ W := one_le_pow₀ (by linarith)
  set A₁ : ℝ := 2 * W * (M₁ + C * M₂ + 1) with hA₁
  have hCM : 0 ≤ C * M₂ := by positivity
  have hA1 : 1 ≤ A₁ := by
    rw [hA₁]
    nlinarith
  obtain ⟨A,D,c',hA,hD',hc',sum⟩ := tests_cost h1 n hρ hK (half_pos hc₀) (A₁ := A₁) (D₁ := Dl)
    (c₁ := c/2) hA1 hD (half_pos hc)
  refine ⟨A,D,c',hA,hD',hc',?_⟩
  intro S _ X T r r₁ y h U ι I x v G Q hr hr₁ near card loc prob hQm hQ
  set t := winnerMoment X T r y (j+1) with ht
  refine sum I _ t h (winner_mono X hr y (j+1)) (fun L a ha => (near L a ha).1) card
    fun L a ha => ?_
  have hb : r₁ - v a ≤ T := tsub_le_self.trans hr₁
  set q : ℝ := K * Real.exp (-c₀ * (2:ℝ) ^ ((L:ℝ) * (1 - om))) with hq
  have hq0 : 0 ≤ q := by positivity
  refine (weight_loss X hc h1 body hr hb y h j L (q := q) hB he (near L a ha).2 (x a)
    (F₀ := fun i => G L a (i + x a)) (Q := Q L a) (fun i => loc L a (i + x a))
    (fun i => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq0).2 (prob L a ha _))
    (hQm L a) (hQ L a ha)).trans ?_
  have two : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  let g : ℕ → ℝ≥0∞ := fun l => if L < l then
    ENNReal.ofReal (Real.exp (-(c/2 * (2:ℝ) ^ ((l:ℝ) * (1 - om))))) * t (h + Dl * 2 ^ l) else 0
  have first : 2 * (q * (W * (2 ^ L) ^ m)) ≤
      A₁ * (K * Real.exp (-(c₀/2) * (2:ℝ) ^ ((L:ℝ) * (1 - om)))) := by
    have p := pay_factor (paid₁ L)
    calc _ = 2 * W * K * ((2 ^ L) ^ m * Real.exp (-c₀ * (2:ℝ) ^ ((L:ℝ) * (1 - om)))) := by
          rw [hq]; ring
      _ ≤ 2 * W * K * (M₁ * Real.exp (-(c₀/2) * (2:ℝ) ^ ((L:ℝ) * (1 - om)))) := by gcongr
      _ = (2 * W * M₁) * (K * Real.exp (-(c₀/2) * (2:ℝ) ^ ((L:ℝ) * (1 - om)))) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hA₁]
          gcongr
          linarith
  have later : ∀ l : ℕ, 2 * (C * Real.exp (-(c * (2:ℝ) ^ ((l:ℝ) * (1 - om)))) *
      (W * (2 ^ l) ^ m)) ≤ A₁ * Real.exp (-(c/2 * (2:ℝ) ^ ((l:ℝ) * (1 - om)))) := by
    intro l
    have p := pay_factor (paid₂ l)
    rw [← neg_mul, ← neg_mul]
    calc _ = 2 * W * C * ((2 ^ l) ^ m * Real.exp (-c * (2:ℝ) ^ ((l:ℝ) * (1 - om)))) := by ring
      _ ≤ 2 * W * C * (M₂ * Real.exp (-(c/2) * (2:ℝ) ^ ((l:ℝ) * (1 - om)))) := by gcongr
      _ = (2 * W * (C * M₂)) * Real.exp (-(c/2) * (2:ℝ) ^ ((l:ℝ) * (1 - om))) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hA₁]
          gcongr
          linarith
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  refine add_le_add ?_ ?_
  · simp only [levelPrice, Nat.mul_zero, Nat.add_zero]
    rw [two, ← mul_assoc (ENNReal.ofReal q), ← ENNReal.ofReal_mul hq0, ← mul_assoc,
      ← ENNReal.ofReal_mul zero_le_two]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal first) _
  · calc _ ≤ ∑' J, ENNReal.ofReal A₁ * g (L + 9 * (J+1)) := by
          refine tsum_le_tsum fun J => ?_
          have hl : L < L + 9 * (J+1) := by omega
          simp only [g, ite_eq_left hl, levelPrice]
          rw [two, ← mul_assoc (ENNReal.ofReal (C * _)), ← ENNReal.ofReal_mul (by positivity),
            ← mul_assoc, ← ENNReal.ofReal_mul zero_le_two, ← mul_assoc (ENNReal.ofReal A₁),
            ← ENNReal.ofReal_mul (by linarith : 0 ≤ A₁)]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (later _)) _
      _ ≤ _ := by
          rw [ENNReal.tsum_mul_left]
          exact mul_le_mul_right (tsum_comp_le_tsum_of_injective (level_injective L) g) _

end TetrominoDeposition.Mix
