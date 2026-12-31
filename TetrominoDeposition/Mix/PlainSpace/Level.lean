/-
Le Chen. Plain spatial bound: the probability that the gradients at two
ages S ≤ T ≤ D S are out of order. Book, Chapter 19, E:mix-19. The starts are counted in
sticky units, so the constants are free of the fraction.
-/
module

public import TetrominoDeposition.Mix.PlainSpace.Order
public import TetrominoDeposition.Mix.LocalMotion.Straight
public import TetrominoDeposition.Mix.LocalMotion.Depth
public import TetrominoDeposition.Ages.BoxOrder
public import TetrominoDeposition.Ages.GuardPenaltyStep
public import TetrominoDeposition.Cell.SpatialComparisonClosure
public import TetrominoDeposition.Exchange.Proof

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.PlainSpace

open Graphical Cell Cell.SpatialTest
open Ages (Diagram)

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

/-- The height at `(y,t)` of the run of age `l` from the line of slope `u`. -/
def height (t l u : ℝ) (y : ℤ) (ω : Ω) : ℝ := X.score (t - l) l u y ω + u * y

/-- The increment of that run over the bond `(i,i+1)`. -/
def rise (t l u : ℝ) (i : ℤ) (ω : Ω) : ℝ := height X t l u (i + 1) ω - height X t l u i ω

lemma search_ae : ∀ᵐ ω ∂X.law, good (X.N ω) ∧ exactDepth (X.N ω) := search_event X.clocks.1

variable {X}

/-- At one age the increments rise with the slope. -/
lemma rise_mono {ω : Ω} (hn : good (X.N ω)) (t l : ℝ) {u w : ℝ} (h : u ≤ w) (i : ℤ) :
    rise X t l u i ω ≤ rise X t l w i ω := by
  have := Diagram.score_order hn (t - l) l h (lt_add_one i).le
  simp only [rise, height]
  simp only at this
  linarith

variable (X)

/-- The failures of one level: a far start, a late score off its speed, or an early score off its
mean at one of the starts. -/
def levelBad (t S T : ℝ) (i : ℤ) (w β z ε : ℝ) : Set Ω :=
  (⋃ j ∈ ({i, i + 1} : Finset ℤ),
      {ω | ∃ x q, X.HasScore (t - S) S 0 x j ω q ∧ 24 * S < |(x : ℝ) - j|}) ∪
    (⋃ p ∈ ({(w, i + 1), (β, i + 1), (β, i), (z, i)} : Finset (ℝ × ℤ)),
      {ω | ε < |X.score (t - S) S p.1 p.2 ω - S * X.speed p.1|}) ∪
    ⋃ p ∈ ({w, z} : Finset ℝ) ×ˢ Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋),
      {ω | ε < |X.score (t - T) (T - S) p.1 p.2 ω - X.mean (T - S) p.1|}

variable {X}

/-- Outside the failures the increments are ordered, whatever the two ages are. -/
lemma rise_order {ω : Ω} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) {t S T : ℝ}
    (hS : 0 ≤ S) (hST : S ≤ T) (hT : T ≤ t) {i : ℤ} {w β z Δ : ℝ} (hw : -(1 / 2) ≤ w)
    (h₁ : w < β) (h₂ : β < z) (hz : z ≤ 1 / 2) (big : 1 ≤ S * Δ)
    (gap : Δ ≤ min (β - w) (z - β) * (secant X.speed β z - secant X.speed w β))
    (hb : ω ∉ levelBad X t S T i w β z (S * Δ / 16)) {l₁ l₂ : ℝ} (hl₁ : l₁ = S ∨ l₁ = T)
    (hl₂ : l₂ = S ∨ l₂ = T) : rise X t l₁ w i ω ≤ rise X t l₂ z i ω := by
  simp only [levelBad, mem_union, not_or, mem_iUnion, not_exists] at hb
  obtain ⟨⟨b₁,b₂⟩,b₃⟩ := hb
  have hε : 0 ≤ S * Δ / 16 := by linarith
  have reach : ∀ j ∈ ({i, i + 1} : Finset ℤ), ∀ y q, X.HasScore (t - S) S 0 y j ω q →
      |(y : ℝ) - i| ≤ 24 * S + 1 := by
    intro j hj y q hq
    have h := b₁ j hj
    simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at h
    have h' := h y q hq
    have hji : |(j : ℝ) - i| ≤ 1 := by
      rcases Finset.mem_insert.1 hj with e | e
      · rw [e, sub_self, abs_zero]; exact zero_le_one
      · rw [Finset.mem_singleton.1 e]; push_cast; rw [add_sub_cancel_left, abs_one]
    have := abs_sub_le (y : ℝ) j i
    linarith
  have late : ∀ p ∈ ({(w, i + 1), (β, i + 1), (β, i), (z, i)} : Finset (ℝ × ℤ)),
      |X.score (t - S) S p.1 p.2 ω - S * X.speed p.1| ≤ S * Δ / 16 := fun p hp => by
    have := b₂ p hp
    simpa only [mem_ofPred_eq, not_lt] using this
  have early : ∀ u ∈ ({w, z} : Finset ℝ), ∀ l, l = S ∨ l = T → ∃ μ : ℝ, ∀ y : ℤ,
      |(y : ℝ) - i| ≤ 24 * S + 1 → |X.score (t - l) (l - S) u y ω - μ| ≤ S * Δ / 16 := by
    rintro u hu l (rfl | rfl)
    · refine ⟨0,fun y _ => ?_⟩
      rw [sub_self, Diagram.score_instant hn hd, sub_zero, abs_zero]
      exact hε
    · refine ⟨X.mean (l - S) u,fun y hy => ?_⟩
      have hy' : y ∈ Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋) := by
        have k : |y - i| ≤ ⌊24 * S + 1⌋ := Int.le_floor.2 (by push_cast; exact hy)
        have := abs_le.1 k
        exact Finset.mem_Icc.2 (by omega)
      have := b₃ (u,y) (Finset.mem_product.2 ⟨hu,hy'⟩)
      simpa only [mem_ofPred_eq, not_lt] using this
  obtain ⟨μ,hμ⟩ := early w (by simp) l₁ hl₁
  obtain ⟨ν,hν⟩ := early z (by simp) l₂ hl₂
  have g₁ : S ≤ l₁ ∧ l₁ ≤ t := by rcases hl₁ with rfl | rfl <;> constructor <;> linarith
  have g₂ : S ≤ l₂ ∧ l₂ ≤ t := by rcases hl₂ with rfl | rfl <;> constructor <;> linarith
  have p₁ : 0 < β - w := sub_pos.2 h₁
  have p₂ : 0 < z - β := sub_pos.2 h₂
  have sep : (S * X.speed β - S * X.speed w) / (β - w) + 4 * (S * Δ / 16) / (β - w) + 1 ≤
      (S * X.speed z - S * X.speed β) / (z - β) - 4 * (S * Δ / 16) / (z - β) := by
    set m := min (β - w) (z - β) with hmd
    have hm : 0 < m := lt_min p₁ p₂
    have m₁ : m ≤ β - w := min_le_left _ _
    have m₂ : m ≤ z - β := min_le_right _ _
    have hSΔ : 0 ≤ S * Δ := by linarith
    have a₁ : 4 * (S * Δ / 16) / (β - w) ≤ S * Δ / 4 / m := by
      rw [show 4 * (S * Δ / 16) = S * Δ / 4 by ring]; gcongr
    have a₂ : 4 * (S * Δ / 16) / (z - β) ≤ S * Δ / 4 / m := by
      rw [show 4 * (S * Δ / 16) = S * Δ / 4 by ring]; gcongr
    have a₃ : S * Δ / m ≤ S * (secant X.speed β z - secant X.speed w β) := by
      rw [div_le_iff₀ hm]
      calc S * Δ ≤ S * (m * (secant X.speed β z - secant X.speed w β)) := by gcongr
        _ = _ := by ring
    have a₄ : 1 ≤ S * Δ / 2 / m := by
      rw [div_div, le_div_iff₀ (by positivity)]
      linarith
    have a₅ : S * Δ / m = S * Δ / 4 / m + S * Δ / 4 / m + S * Δ / 2 / m := by ring
    have a₆ : S * (secant X.speed β z - secant X.speed w β) =
        (S * X.speed z - S * X.speed β) / (z - β) -
          (S * X.speed β - S * X.speed w) / (β - w) := by
      simp only [secant]; ring
    linarith
  have key := age_order (X := X) (ω := ω) Exchange.exchangeStarts hn hd (s := t - S) (S := S)
    (a₁ := t - l₁) (p₁ := l₁ - S) (a₂ := t - l₂) (p₂ := l₂ - S) hS (by linarith [g₁.2])
    (by linarith [g₁.1]) (by linarith [g₂.2]) (by linarith [g₂.1]) (by ring) (by ring) (i := i)
    h₁ h₂ reach hμ hν (late (w,i+1) (by simp)) (late (z,i) (by simp)) (late (β,i+1) (by simp))
    (late (β,i) (by simp)) sep
  rw [sub_add_cancel, sub_add_cancel] at key
  exact key

/-- **The failures of one level.** The constants do not depend on the fraction. -/
theorem levelBad_tail : ∃ A c : ℝ, 1 ≤ A ∧ 0 < c ∧ c ≤ 1 ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω) (t S T D : ℝ), 1 ≤ S → S < T → T ≤ t →
      T ≤ D * S → ∀ (i : ℤ) (w β z : ℝ), -(1 / 2) ≤ w → w < β → β < z → z ≤ 1 / 2 →
      ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 → X.law.real (levelBad X t S T i w β z (S * Δ / 16)) ≤
        400 * (2 + S) ^ A * Real.exp (-(c * (S * Δ ^ 2 / D))) := by
  obtain ⟨A,c₀,hA,hc₀,straight⟩ := LocalMotion.straight_tail.{v}
  let k := 1 / (4 * (1 + stickyGain 1) ^ 2)
  have hg : 0 < 1 + stickyGain 1 := by
    have : 0 < stickyGain 1 := by unfold stickyGain; positivity
    linarith
  have hk : 0 < k := by positivity
  let c := min 1 (min (c₀ / 256) (k / 256))
  have hc : 0 < c := lt_min one_pos (lt_min (by positivity) (by positivity))
  have c1 : c ≤ 1 := min_le_left _ _
  have c2 : c ≤ c₀ / 256 := (min_le_right _ _).trans (min_le_left _ _)
  have c3 : c ≤ k / 256 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨A,c,hA,hc,c1,?_⟩
  intro Ω _ X t S T D hS hlt hT hD i w β z hw h₁ h₂ hz Δ hΔ hΔ1
  have hST := hlt.le
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hD1 : 1 ≤ D := by
    by_contra h
    push Not at h
    nlinarith
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  set Y := S * Δ ^ 2 / D with hY
  have hY0 : 0 ≤ Y := by positivity
  have hΔ2 : Δ ^ 2 ≤ Δ := by nlinarith
  have hYS : Y ≤ S * Δ ^ 2 := div_le_self (by positivity) hD1
  have hYD : Y ≤ S * Δ := hYS.trans (mul_le_mul_of_nonneg_left hΔ2 hS0.le)
  have hYs : Y ≤ S := hYD.trans (mul_le_of_le_one_right hS0.le hΔ1)
  have h2S : 1 ≤ 2 + S := by linarith
  have hpow : 2 + S ≤ (2 + S) ^ A := by
    calc 2 + S = (2 + S) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h2S hA
  set E := Real.exp (-(c * Y)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have band : ∀ u, u = w ∨ u = β ∨ u = z → |u| ≤ 1 := by
    rintro u (rfl | rfl | rfl) <;> rw [abs_le] <;> constructor <;> linarith
  have near : ∀ j ∈ ({i, i + 1} : Finset ℤ), X.law.real {ω | ∃ x q,
      X.HasScore (t - S) S 0 x j ω q ∧ 24 * S < |(x : ℝ) - j|} ≤ 3 * E := fun j _ => by
    refine (LocalMotion.depth_tail X (by linarith) hS j).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
    nlinarith
  have late : ∀ p ∈ ({(w, i + 1), (β, i + 1), (β, i), (z, i)} : Finset (ℝ × ℤ)),
      X.law.real {ω | S * Δ / 16 < |X.score (t - S) S p.1 p.2 ω - S * X.speed p.1|} ≤
        2 * (2 + S) ^ A * E := by
    intro p hp
    have hu : |p.1| ≤ 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact band _ (Or.inl rfl)
      · exact band _ (Or.inr (Or.inl rfl))
      · exact band _ (Or.inr (Or.inl rfl))
      · exact band _ (Or.inr (Or.inr rfl))
    have h := straight Ω X p.1 hu (t - S) S (Δ / 16) (by linarith) hS (by positivity)
      (by linarith) p.2
    rw [show Δ / 16 * S = S * Δ / 16 by ring] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
      (by positivity))
    calc c * Y ≤ c₀ / 256 * (S * Δ ^ 2) := mul_le_mul c2 hYS hY0 (by positivity)
      _ = c₀ * (Δ / 16) ^ 2 * S := by ring
  have early : ∀ p ∈ ({w, z} : Finset ℝ) ×ˢ
      Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋),
      X.law.real {ω | S * Δ / 16 < |X.score (t - T) (T - S) p.1 p.2 ω - X.mean (T - S) p.1|} ≤
        2 * E := by
    intro p hp
    have hu : |p.1| ≤ 1 := by
      have := (Finset.mem_product.1 hp).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact band _ (this.elim Or.inl fun h => Or.inr (Or.inr h))
    have hp0 : 0 < T - S := sub_pos.2 hlt
    refine (score_slab_tail_at X zero_le_one hu (by linarith) hp0 (by positivity) p.2).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    rw [neg_mul]
    refine neg_le_neg ?_
    have hm : Y / 256 ≤ min ((S * Δ / 16) ^ 2 / (T - S)) (S * Δ / 16) := by
      refine le_min ?_ (by linarith)
      rw [le_div_iff₀ hp0]
      have e : Y * D = S * Δ ^ 2 := div_mul_cancel₀ _ hD0.ne'
      calc Y / 256 * (T - S) ≤ Y / 256 * (D * S) := by gcongr; linarith
        _ = Y * D * S / 256 := by ring
        _ = (S * Δ / 16) ^ 2 := by rw [e]; ring
    calc c * Y ≤ k / 256 * Y := mul_le_mul_of_nonneg_right c3 hY0
      _ = k * (Y / 256) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hk.le
  have n₁ : (({i, i + 1} : Finset ℤ).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
  have n₂ : (({(w, i + 1), (β, i + 1), (β, i), (z, i)} : Finset (ℝ × ℤ)).card : ℝ) ≤ 4 := by
    exact_mod_cast Finset.card_le_four
  have n₃ : ((({w, z} : Finset ℝ) ×ˢ
      Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋)).card : ℝ) ≤ 2 * (48 * S + 3) := by
    rw [Finset.card_product, Nat.cast_mul]
    have h1 : (({w, z} : Finset ℝ).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    have h2 : ((Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋)).card : ℝ) ≤ 48 * S + 3 := by
      have hf : 0 ≤ ⌊24 * S + 1⌋ := Int.floor_nonneg.2 (by positivity)
      have e : ((Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋)).card : ℤ) =
          2 * ⌊24 * S + 1⌋ + 1 := by
        rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
      have e' : ((Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋)).card : ℝ) =
          2 * (⌊24 * S + 1⌋ : ℝ) + 1 := by exact_mod_cast e
      rw [e']
      linarith [Int.floor_le (24 * S + 1)]
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by norm_num)
  have u₁ := Competition.union_real (P := X.law) _ _ near
  have u₂ := Competition.union_real (P := X.law) _ _ late
  have u₃ := Competition.union_real (P := X.law) _ _ early
  have hP0 : 0 < (2 + S) ^ A := by positivity
  have v₁ := u₁.trans (mul_le_mul_of_nonneg_right n₁ (by positivity))
  have v₂ := u₂.trans (mul_le_mul_of_nonneg_right n₂ (by positivity))
  have v₃ := u₃.trans (mul_le_mul_of_nonneg_right n₃ (by positivity))
  have h₃ := measureReal_union_le (μ := X.law)
    ((⋃ j ∈ ({i, i + 1} : Finset ℤ),
      {ω | ∃ x q, X.HasScore (t - S) S 0 x j ω q ∧ 24 * S < |(x : ℝ) - j|}) ∪
    (⋃ p ∈ ({(w, i + 1), (β, i + 1), (β, i), (z, i)} : Finset (ℝ × ℤ)),
      {ω | S * Δ / 16 < |X.score (t - S) S p.1 p.2 ω - S * X.speed p.1|}))
    (⋃ p ∈ ({w, z} : Finset ℝ) ×ˢ Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋),
      {ω | S * Δ / 16 < |X.score (t - T) (T - S) p.1 p.2 ω - X.mean (T - S) p.1|})
  have h₄ := measureReal_union_le (μ := X.law)
    (⋃ j ∈ ({i, i + 1} : Finset ℤ),
      {ω | ∃ x q, X.HasScore (t - S) S 0 x j ω q ∧ 24 * S < |(x : ℝ) - j|})
    (⋃ p ∈ ({(w, i + 1), (β, i + 1), (β, i), (z, i)} : Finset (ℝ × ℤ)),
      {ω | S * Δ / 16 < |X.score (t - S) S p.1 p.2 ω - S * X.speed p.1|})
  have hPE : (2 + S) * E ≤ (2 + S) ^ A * E := mul_le_mul_of_nonneg_right hpow hE0.le
  have hSE : 0 ≤ S * E := by positivity
  unfold levelBad
  nlinarith

/-- **One level.** The increments at two ages are out of order with small probability. -/
theorem level_tail : ∃ A c : ℝ, 1 ≤ A ∧ 0 < c ∧ c ≤ 1 ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω) (t S T D : ℝ), 1 ≤ S → S ≤ T → T ≤ t →
      T ≤ D * S → ∀ (i : ℤ) (w β z : ℝ), -(1 / 2) ≤ w → w < β → β < z → z ≤ 1 / 2 →
      ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
        Δ ≤ min (β - w) (z - β) * (secant X.speed β z - secant X.speed w β) →
        ∀ l₁ l₂ : ℝ, l₁ = S ∨ l₁ = T → l₂ = S ∨ l₂ = T →
          X.law.real {ω | rise X t l₂ z i ω < rise X t l₁ w i ω} ≤
            400 * (2 + S) ^ A * Real.exp (-(c * (S * Δ ^ 2 / D))) := by
  obtain ⟨A,c,hA,hc,c1,bad⟩ := levelBad_tail.{v}
  refine ⟨A,c,hA,hc,c1,?_⟩
  intro Ω _ X t S T D hS hST hT hD i w β z hw h₁ h₂ hz Δ hΔ hΔ1 gap l₁ l₂ hl₁ hl₂
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hD1 : 1 ≤ D := by
    by_contra h
    push Not at h
    nlinarith
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  set Y := S * Δ ^ 2 / D with hY
  have hY0 : 0 ≤ Y := by positivity
  have hΔ2 : Δ ^ 2 ≤ Δ := by nlinarith
  have hYS : Y ≤ S * Δ ^ 2 := div_le_self (by positivity) hD1
  have hYD : Y ≤ S * Δ := hYS.trans (mul_le_mul_of_nonneg_left hΔ2 hS0.le)
  have hYs : Y ≤ S := hYD.trans (mul_le_of_le_one_right hS0.le hΔ1)
  have h2S : 1 ≤ 2 + S := by linarith
  have hpow : 2 + S ≤ (2 + S) ^ A := by
    calc 2 + S = (2 + S) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h2S hA
  set E := Real.exp (-(c * Y)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  by_cases big : 1 ≤ S * Δ
  swap
  · -- small scales: the bound is at least one
    have h1 : c * Y ≤ 1 := by
      push Not at big
      nlinarith
    have h2 : Real.exp (-1) ≤ E := Real.exp_le_exp.2 (by linarith)
    have h3 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos 1) Real.exp_one_lt_three.le
    refine measureReal_le_one.trans ?_
    have h4 : 400 * 1 * (1 / 3) ≤ 400 * (2 + S) ^ A * E := by
      have : 1 ≤ (2 + S) ^ A := h2S.trans hpow
      gcongr
      exact h3.trans h2
    linarith
  rcases hST.eq_or_lt with rfl | hlt
  · -- one age only
    have e₁ : l₁ = S := hl₁.elim id id
    have e₂ : l₂ = S := hl₂.elim id id
    have h0 : X.law.real {ω | rise X t l₂ z i ω < rise X t l₁ w i ω} = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      rw [← measureReal_empty (μ := X.law)]
      refine real_event_le ?_
      filter_upwards [search_ae X] with ω hω hlt
      rw [e₁, e₂] at hlt
      exact absurd hlt (not_lt.2 (rise_mono hω.1 t S (h₁.trans h₂).le i))
    rw [h0]; positivity
  have cover : ∀ᵐ ω ∂X.law, ω ∈ {ω | rise X t l₂ z i ω < rise X t l₁ w i ω} →
      ω ∈ levelBad X t S T i w β z (S * Δ / 16) := by
    filter_upwards [search_ae X] with ω hω hlt
    by_contra hb
    exact absurd hlt (not_lt.2 (rise_order hω.1 hω.2 hS0.le hST hT hw h₁ h₂ hz big gap hb
      hl₁ hl₂))
  exact (real_event_le cover).trans (bad Ω X t S T D hS hlt hT hD i w β z hw h₁ h₂ hz Δ hΔ hΔ1)

end TetrominoDeposition.Mix.PlainSpace
