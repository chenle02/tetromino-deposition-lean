/-
Le Chen. Proof of L:mix-a35, fifth part: one pair on the space of the
clocks alone. The coins that choose the walk live on a product space, and the event does not
read them. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Joins.OnePair
import TetrominoDeposition.Ages.BandCurvature
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix.Joins

open Graphical Cell Ring.Join
open Ages (Diagram)

universe v

variable {S : Type v} [MeasurableSpace S]

/-- The same clocks on the product with a sequence of coins. -/
def withCoins (X : Diagram S) : Diagram (S × (ℕ → ℝ)) where
  α := X.α
  pos := X.pos
  law := X.law.prod coins
  prob := inferInstance
  N := fun q => X.N q.1
  B := fun q => X.B q.1
  clocks := (coin_space X.clocks).1

/-- The output x at the sticky age s + t is joined to the input y at s by a route that costs at
most K. -/
def Linked (X : Diagram S) (s t : ℝ) (x y : ℤ) (K : ℝ) (ω : S) : Prop :=
  ∃ (cs : List ℤ) (q : ℤ), Route (X.N ω) (marks (X.B ω)) (X.physical s) x
      (Ioc (X.physical s) (X.physical (s + t))) cs y q ∧
    t * X.speed 0 - (X.d * q - X.drift * t) ≤ K

/-- The facts of the scale that the grids use: one function B gives the scale at all ages from t₀
on, with these ratios, and B(t) ≤ √t. -/
def ScaleFn (X : Diagram S) (t₀ a b R : ℝ) (B : ℝ → ℝ) : Prop :=
  Ratios B t₀ a b R ∧ ∀ s, t₀ ≤ s → IsScale X s (B s) ∧ B s ≤ √s ∧ ∀ A, IsScale X s A → A = B s

/-- **L:mix-a35 for one pair**, together with the ratios that give the exponent. -/
theorem linked_scale (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v})
    (hd : UniformDirections.{v}) : ∃ t₀ a b R : ℝ, 1 ≤ t₀ ∧ 0 < a ∧ a < b ∧ b < 1/2 ∧ 1 ≤ R ∧
      (∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), ∃ B, ScaleFn X t₀ a b R B) ∧
      ∀ D : ℝ, 1 ≤ D → ∃ K Cst ts : ℝ, 0 ≤ K ∧ 0 ≤ Cst ∧ 16 ≤ ts ∧ t₀ ≤ ts ∧
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (u t s A : ℝ) (x y : ℤ), 1 ≤ u →
          u * ts ≤ t → 0 ≤ s → IsScale X t A → |(y : ℝ) - x| ≤ D * A ^ 2 →
            X.law {ω | ¬ Linked X s t x y (K * A * u ^ (2 * a)⁻¹) ω} ≤
              ENNReal.ofReal (Cst * exp (-u)) := by
  obtain ⟨c, C, s₀, hc, hC, -, rules⟩ := rules_exist hd
  obtain ⟨C', s', s₁, h1, h2, h3, scale⟩ := id hs
  obtain ⟨t₀, a, b, R, hs₁, ht₀, ha, hab, hb, hR, ratios⟩ := sticky_ratios hs hr (max s₀ s₁)
  have full (S : Type v) [MeasurableSpace S] (X : Diagram S) : ∃ B, ScaleFn X t₀ a b R B := by
    obtain ⟨B, hB, hBs⟩ := ratios S X
    refine ⟨B, hB, fun r h => ?_⟩
    have k := scale S X r (((le_max_right _ _).trans hs₁).trans h)
    exact ⟨hBs r h, (k.2 _ (hBs r h)).2, fun A hA => k.1.unique hA (hBs r h)⟩
  refine ⟨t₀, a, b, R, ht₀, ha, hab, hb, hR, full, fun D hD => ?_⟩
  obtain ⟨K, Cst, ts, hK, hCst, hts, hts0, pair⟩ :=
    pair_cost.{v} ht₀ ha hab hb hR hc hC hD
  refine ⟨K, Cst, ts, hK, hCst, hts, hts0, fun S _ X u t s A x y hu ht hs0 hA hxy => ?_⟩
  obtain ⟨B, hB, hBs⟩ := full S X
  obtain ⟨F, hF⟩ := rules X.α t₀ B X.pos ((le_max_left _ _).trans hs₁)
  have htt : t₀ ≤ t :=
    hts0.trans ((le_mul_of_one_le_left (by linarith) hu).trans ht)
  have hAB : A = B t := (hBs t htt).2.2 A hA
  subst hAB
  have hB0 : B t₀ ≤ √t₀ := (hBs t₀ le_rfl).2.1
  obtain ⟨-, m1, m2, m3, m4⟩ := coin_space X.clocks
  have hv : (withCoins X).speed = X.speed := Diagram.speed_same _ _ rfl
  have hscale (r : ℝ) (h : t₀ ≤ r) : IsScale (withCoins X) r (B r) := by
    have := (hBs r h).1
    unfold IsScale at this ⊢
    rwa [hv]
  have key := pair (S × (ℕ → ℝ)) (withCoins X) B F (fun j q => q.2 j) hB hB0 hscale hF m1 m3 m2 m4
    u t s x y hu ht hs0 hxy
  rw [hv] at key
  exact (clock_event X.law {ω | ¬ Linked X s t x y (K * B t * u ^ (2 * a)⁻¹) ω}).symm.le.trans key

/-- **L:mix-a35 for one pair.** The exponent k is chosen before the radius D, and all constants
before the space and the fraction. -/
theorem linked_prob (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v})
    (hd : UniformDirections.{v}) : ∃ k : ℝ, 1 ≤ k ∧ ∀ D : ℝ, 1 ≤ D →
      ∃ K Cst ts : ℝ, 0 ≤ K ∧ 0 ≤ Cst ∧ 16 ≤ ts ∧
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (u t s A : ℝ) (x y : ℤ), 1 ≤ u →
          u * ts ≤ t → 0 ≤ s → IsScale X t A → |(y : ℝ) - x| ≤ D * A ^ 2 →
            X.law {ω | ¬ Linked X s t x y (K * A * u ^ k) ω} ≤
              ENNReal.ofReal (Cst * exp (-u)) := by
  obtain ⟨t₀, a, b, R, -, ha, hab, hb, -, -, h⟩ := linked_scale hs hr hd
  refine ⟨(2 * a)⁻¹, (one_le_inv₀ (by linarith)).2 (by linarith), fun D hD => ?_⟩
  obtain ⟨K, Cst, ts, h1, h2, h3, -, h4⟩ := h D hD
  exact ⟨K, Cst, ts, h1, h2, h3, h4⟩

end TetrominoDeposition.Mix.Joins
