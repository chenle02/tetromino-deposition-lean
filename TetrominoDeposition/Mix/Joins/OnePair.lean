/-
Le Chen. Proof of L:mix-a35, fourth part: one pair with its whole cost.
The stages and the last stage of `PairRoute` are joined into one route, the last stage is
priced by `Price`, and its price is absorbed in the scale, with constants common to all
fractions. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Joins.Price
public import TetrominoDeposition.Ring.Join.Ends
public import TetrominoDeposition.Cell.JoinRoute
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix.Joins

open Graphical Cell Ring.Join
open Ages (Diagram)

universe v

/-- One comparison function with these ratios lies below all scales that have them and are at least
1 at t₀. A constant for it serves all of them. -/
lemma low_ratios {t₀ a b R : ℝ} (ht : 1 ≤ t₀) (ha : 0 < a) (hab : a < b) (hb : b < 1/2)
    (hR : 1 ≤ R) : ∃ E : ℝ → ℝ, Ratios E t₀ a b 1 ∧
      ∀ B : ℝ → ℝ, Ratios B t₀ a b R → 1 ≤ B t₀ → ∀ t, t₀ ≤ t → E t ≤ B t := by
  have h0 : 0 < t₀ := by linarith
  have hR0 : 0 < R := by linarith
  let E : ℝ → ℝ := fun h => 1 / R * (h / t₀) ^ a
  have pos (t : ℝ) (h : t₀ ≤ t) : 0 < E t := by
    have := Real.rpow_pos_of_pos (div_pos (h0.trans_le h) h0) a
    positivity
  have rat (s t : ℝ) (h : t₀ ≤ s) (k : s ≤ t) : E t / E s = (t / s) ^ a := by
    have h1 : 0 < s := by linarith
    have h2 : 0 < t := by linarith
    have h3 := (Real.rpow_pos_of_pos (div_pos h1 h0) a).ne'
    have e : t / t₀ = t / s * (s / t₀) := by field_simp
    simp only [E]
    rw [e, Real.mul_rpow (by positivity) (by positivity)]
    field_simp
  refine ⟨E, ⟨ht, ha, hab, hb, le_rfl, pos, fun s h t _ k => ?_, fun s t h k => ?_⟩,
    fun B hB h3 t h4 => ?_⟩
  · have h1 : 0 ≤ s / t₀ := div_nonneg (h0.le.trans h) h0.le
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow h1 (div_le_div_of_nonneg_right k h0.le) ha.le) (by positivity)
  · have h1 : 0 < s := by linarith
    have h2 : 1 ≤ t / s := (one_le_div h1).2 k
    rw [rat s t h k, div_one, one_mul, Real.sqrt_eq_rpow]
    exact ⟨le_rfl, Real.rpow_le_rpow_of_exponent_le h2 hab.le,
      Real.rpow_le_rpow_of_exponent_le h2 (hab.trans hb).le⟩
  · have h6 : 0 ≤ (t / t₀) ^ a := Real.rpow_nonneg (div_nonneg (h0.le.trans h4) h0.le) _
    exact le_trans (by
      simp only [E]
      gcongr) (ratio_low hB h4)

/-- The length of the last stage is at most a multiple of the scale at t, with a constant common to
all scales that have these ratios and are at least 1 at t₀. -/
lemma length_absorb {t₀ a b R C₁ ts : ℝ} (ht : 1 ≤ t₀) (ha : 0 < a) (hab : a < b)
    (hb : b < 1/2) (hR : 1 ≤ R) (hC₁ : 1 ≤ C₁) (hts : 0 < ts) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B : ℝ → ℝ, Ratios B t₀ a b R → 1 ≤ B t₀ →
      ∀ (u t : ℝ) (J : ℕ), 1 ≤ u → t₀ ≤ t →
        stageLen t J < 2 * stageCount C₁ (2 * a)⁻¹ u J * ts →
        stageLen t J ≤ A * B t * u ^ (2 * a)⁻¹ := by
  obtain ⟨E, hE, low⟩ := low_ratios ht ha hab hb hR
  obtain ⟨A, h1, h2⟩ := cost_absorb hE hC₁ hts
  refine ⟨A, h1, fun B hB h3 u t J hu h4 h5 => (h2 u t J hu h4 h5).trans ?_⟩
  have h7 := low B hB h3 t h4
  have h8 : 0 ≤ u ^ (2 * a)⁻¹ := Real.rpow_nonneg (by linarith) _
  gcongr

/-- L:mix-a35 for one pair. From the output x at the sticky age s + t to the input y at s there is
a route whose cost is at most K B(t) u^k₁, except with probability Cst exp(-u). -/
theorem pair_cost {a b R c C D t₀ : ℝ} (ht₀ : 1 ≤ t₀) (ha : 0 < a) (hab : a < b) (hb2 : b < 1/2)
    (hR1 : 1 ≤ R) (hc : 0 < c) (hC : 1 ≤ C) (hD : 1 ≤ D) :
    ∃ K Cst ts : ℝ, 0 ≤ K ∧ 0 ≤ Cst ∧ 16 ≤ ts ∧ t₀ ≤ ts ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (B : ℝ → ℝ)
        (F : ℝ → Bool → Catalogue × ℝ → ℤ × ℤ) (U : ℕ → S → ℝ),
        Ratios B t₀ a b R → B t₀ ≤ √t₀ → (∀ s, t₀ ≤ s → IsScale X s (B s)) →
        Rules.{v} X.α c C t₀ B F → (∀ j, Measurable (U j)) → (∀ j, HasLaw (U j) unif X.law) →
        iIndepFun U X.law →
        IndepFun (fun ω => (X.N ω, X.B ω)) (fun ω j => U j ω) X.law →
        ∀ (u t s : ℝ) (x y : ℤ), 1 ≤ u → u * ts ≤ t → 0 ≤ s → |(y : ℝ) - x| ≤ D * B t ^ 2 →
          X.law {ω | ¬ ∃ (cs : List ℤ) (q : ℤ),
              Route (X.N ω) (marks (X.B ω)) (X.physical s) x
                (Ioc (X.physical s) (X.physical (s + t))) cs y q ∧
              t * X.speed 0 - (X.d * q - X.drift * t) ≤ K * B t * u ^ (2 * a)⁻¹} ≤
            ENNReal.ofReal (Cst * exp (-u)) := by
  obtain ⟨C₁, K₂, Cst, ts, hC₁, hK₂, hCst, hts, hts0, path⟩ :=
    pair_path.{v} ht₀ ha hab hb2 hR1 hc hC hD
  obtain ⟨A, hA0, hA⟩ := length_absorb ht₀ ha hab hb2 hR1 hC₁ (by linarith : 0 < ts)
  refine ⟨K₂ + 82 * A, Cst + 3, ts, by positivity, by linarith, hts, hts0, ?_⟩
  intro S _ X B F U hR hB0 hs hF hUm hUl hUi hXU u t s x y hu ht hs0 hxy
  have htsu : ts ≤ u * ts := le_mul_of_one_le_left (by linarith) hu
  obtain ⟨J, h1, h2, h3⟩ := path S X B F U hR hB0 hs hF hUm hUl hUi hXU u t (X.physical s) x y
    hu ht hxy
  have h4 := hA B hR (hs t₀ le_rfl).1 u t J hu (hts0.trans (htsu.trans ht)) h2
  set h := stageLen t J
  have hh1 : 16 * u ≤ h := by nlinarith
  have hh : 0 < h := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hd := X.d_pos
  have phys (r : ℝ) (hr : 0 ≤ r) : X.physical s + len X r = X.physical (s + r) := by
    rw [len, Diagram.physical, Diagram.physical, add_div,
      Real.toNNReal_add (div_nonneg hs0 X.pos.le) (div_nonneg hr X.pos.le)]
  rw [phys h hh.le, phys t ht0] at h3
  let sa : Time := ⟨s, hs0⟩
  let ha' : Time := ⟨h, hh.le⟩
  set Y := Finset.Icc (y - ⌊h / 2⌋) (y + ⌊h / 2⌋)
  have hY : (Y.card : ℝ) ≤ h + 1 := by
    have h5 : 0 ≤ ⌊h / 2⌋ := Int.floor_nonneg.2 (by linarith)
    have h6 : ((Y.card : ℤ) : ℝ) = 2 * ⌊h / 2⌋ + 1 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by linarith)]
      push_cast
      ring
    rw [Int.cast_natCast] at h6
    linarith [Int.floor_le (h / 2)]
  have price := priced_prob X (A := sa) (B := sa + ha') Y (by linarith : 1 ≤ h) le_self_add (by
    rw [NNReal.coe_add]
    change s + h - s ≤ 2 * h
    linarith)
  have price' : X.law {ω | ¬ Priced X sa (sa + ha') Y h ω} ≤ ENNReal.ofReal (3 * exp (-u)) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal (price.trans ?_)
    calc 3 * (Y.card : ℝ) * exp (-3 * h) ≤ 3 * exp h * exp (-3 * h) := by
          gcongr
          exact hY.trans (Real.add_one_le_exp h)
      _ = 3 * exp (-2 * h) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ 3 * exp (-u) := by
          gcongr
          linarith
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add h3 price')) |>.trans ?_
  · intro ω bad
    by_contra good
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at good
    obtain ⟨⟨z, cs₁, cs₂, r₁, r₂, p1, p2, p3, -, p4⟩, g⟩ := good
    have m1 : X.physical s ≤ X.physical (s + h) := (phys h hh.le) ▸ le_self_add
    have m2 : X.physical (s + h) ≤ X.physical (s + t) := by
      apply Real.toNNReal_le_toNNReal
      have : h ≤ t := div_le_self ht0 (one_le_pow₀ (by norm_num))
      exact div_le_div_of_nonneg_right (by linarith) X.pos.le
    have hz : z ∈ Y := by
      have h5 : |z - y| ≤ ⌊h / 2⌋ := Int.le_floor.2 (by push_cast; exact p4)
      have h6 := abs_le.1 h5
      exact Finset.mem_Icc.2 ⟨by linarith, by linarith⟩
    have h7 := g.cost X hh.le (by
      rw [NNReal.coe_add]
      change s + h - s ≤ 2 * h
      linarith) hz (le_refl sa) le_self_add (le_refl _) (cs := cs₂) (y := y) (q := r₂)
      (by rw [NNReal.coe_add]; exact p2)
    rw [NNReal.coe_add, add_sub_cancel_left] at h7
    change h * X.speed 0 - (X.d * r₂ - X.drift * h) ≤ 82 * h at h7
    have h8 := mul_le_mul_of_nonneg_left p3 hd.le
    have h9 : X.d * (level X (t - h) - K₂ * B t * u ^ (2 * a)⁻¹ / X.d) =
        (t - h) * X.speed 0 + X.drift * (t - h) - K₂ * B t * u ^ (2 * a)⁻¹ := by
      unfold level
      field_simp
    rw [h9] at h8
    refine bad ⟨_, _, join_route m1 m2 p1 p2, ?_⟩
    push_cast
    linarith
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end TetrominoDeposition.Mix.Joins
