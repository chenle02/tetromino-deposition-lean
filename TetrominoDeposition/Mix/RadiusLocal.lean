/-
Le Chen. L:mix-shell-path and the returns of L:mix-shell-ends in the units of
`UniformGoodRadius`: time in r / α, space in A_r² and cost in A_r / √α. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RadiusField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Radii

open Ages (Diagram)
open Cell (AxisZ)
open Shells Shells.Variables Nested

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {Y : AxisZ} {o : ZeroOption} {p : History}
  {a b c d e : Layer} {A : ℝ → ℝ}
  {qs lam ε M f γ W r s₀ S₁ N κ Z B₀ C t₁ α₀ R s t h K B T L δ η : ℝ} {m k : ℕ}

/-! ### Units -/

lemma cost_le (X : Diagram S) (p : History) {u : ℝ} :
    p.cost (rawSpeed X) ≤ u / X.d ↔ historyCost X p ≤ u := by
  rw [raw_cost, le_div_iff₀' X.d_pos]

lemma le_cost (X : Diagram S) (p : History) {u : ℝ} :
    u / X.d ≤ p.cost (rawSpeed X) ↔ u ≤ historyCost X p := by
  rw [raw_cost, div_le_iff₀' X.d_pos]

lemma near_time (X : Diagram S) : nearTime (T * (r / X.α)) a ↔ |X.α * time a| ≤ T * r := by
  have hα := X.pos
  unfold nearTime
  rw [abs_mul, abs_of_pos hα, ← mul_div_assoc, le_div_iff₀' hα]

lemma age_of_time (X : Diagram S) (h : time b - time a ≤ δ * (r / X.α)) :
    ageBetween X a b ≤ δ * r := by
  rw [← mul_div_assoc, le_div_iff₀' X.pos] at h
  exact h

/-- A path between two layers in [-T r, T r] is in the window. -/
lemma window_of (hT : 2 * T ≤ W) (hr : 0 ≤ r) (hT0 : 0 ≤ T) (ha : |X.α * time a| ≤ T * r)
    (hb : |X.α * time b| ≤ T * r) : InWindow X W r r a b := by
  have h1 := mul_le_mul_of_nonneg_right hT hr
  have h2 := mul_nonneg hT0 hr
  have ea := abs_le.1 ha
  have eb := abs_le.1 hb
  have e : ageBetween X a b = X.α * time b - X.α * time a := mul_sub _ _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [max_self]; linarith
  · rw [max_self]; linarith
  · rw [e]; linarith

/-- The budget at the length h r, for h ≤ 1. -/
lemma budget_short (hr : 0 < r) (hh : 0 < h) (hh1 : h ≤ 1) :
    shellAllowance κ Z r (h * r) = Z * (1 / h) ^ κ := by
  unfold shellAllowance
  rw [mul_div_cancel_right₀ _ hr.ne', show r / (h * r) = 1 / h by field_simp, max_eq_right]
  exact hh1.trans ((one_le_div hh).2 hh1)

namespace Field

section
variable (g : Field X Y A qs lam ε M f γ W r s₀ S₁ N κ Z B₀ C t₁ α₀ R m k)
include g

/-- **Control** of a path of cost at most B A_r with a site within K A_r². -/
lemma control (hK : 0 ≤ K) (hB : 0 ≤ B) (hp : p.Valid Y o)
    (hw : InWindow X W r r p.first p.last) (hc : p.On o c) (hs : |(p.site c:ℝ)| ≤ K * A r ^ 2)
    (hcost : historyCost X p ≤ B * A r) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsm : s₀ ≤ δ * r)
    (h₁ : (R * δ ^ α₀) ^ 2 ≤ η)
    (h₂ : C * (4 * pieceCost M f γ W Z k K B) * (R * δ ^ α₀) ≤ η)
    (h₃ : range M f γ W Z k K B ≤ L) (h₄ : pieceCost M f γ W Z k K B ≤ L) (w : ℝ) :
    Controlled p o (rawSpeed X) w (L * A r ^ 2) (L * (A r / X.d)) (δ * (r / X.α))
      (η * A r ^ 2) := by
  have n := g.near
  have hA := n.A
  have hd := X.d_pos
  refine ⟨fun e he _ => (n.sites hK hB hp hw hc hs hcost he).trans
    (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)), fun e e' he he' hee _ _ => ⟨?_, fun ht => ?_⟩⟩
  · have h5 := (n.piece hK hB hp hw hc hs hcost he he' hee).trans
      (mul_le_mul_of_nonneg_right h₄ (by linarith))
    rw [raw_cost, abs_mul, abs_of_pos hd, ← le_div_iff₀' hd] at h5
    rwa [← mul_div_assoc]
  · exact n.motion hK hB hp hw hc hs hcost he he' hee (g.s₀_ge.trans hsm) (g.scale _ hsm)
      (g.width _ hsm) (age_of_time X ht) (g.shrink hδ hδ1 hsm) h₁ h₂

/-- **L:mix-shell-path.** -/
lemma bounded (hK : 0 ≤ K) (hB : 0 ≤ B) (hT : 2 * T ≤ W) (hT0 : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsm : s₀ ≤ δ * r) (h₁ : (R * δ ^ α₀) ^ 2 ≤ η)
    (h₂ : C * (4 * pieceCost M f γ W Z k K B) * (R * δ ^ α₀) ≤ η)
    (h₃ : range M f γ W Z k K B ≤ L) (h₄ : pieceCost M f γ W Z k K B ≤ L)
    (h₅ : lowCost M Z k K * W ^ γ ≤ L) (h₆ : lowCost M Z k K * δ ^ γ ≤ η) :
    BoundedPaths Y o (rawSpeed X) (r / X.α) (A r ^ 2) (A r / X.d) T K B L δ η := by
  intro p hp ha hb hend
  have n := g.near
  have hr := n.r
  have hA : 0 < A r := by linarith [n.A]
  have hw := window_of hT (by linarith) hT0 ((near_time X).1 ha) ((near_time X).1 hb)
  obtain ⟨c, hc, hs⟩ : ∃ c, p.On o c ∧ |(p.site c:ℝ)| ≤ K * A r ^ 2 := by
    rcases hend with h | h
    · exact ⟨_, on_first hp, by rw [at_first hp]; exact h⟩
    · exact ⟨_, on_last hp, h⟩
  refine ⟨?_, fun ht => ?_, fun hcost => ?_⟩
  · rw [← mul_div_assoc, ← neg_div, le_cost]
    refine le_trans (neg_le_neg ?_) (n.low_all hK hp hw hc hs)
    exact mul_le_mul_of_nonneg_right h₅ hA.le
  · rw [← mul_div_assoc, ← neg_div, le_cost]
    refine le_trans (neg_le_neg ?_) (n.low hK hp hw hc hs)
    have h7 := age_of_time X ht
    have h8 : (max (ageBetween X p.first p.last) 1 / r) ^ γ ≤ δ ^ γ := by
      refine Real.rpow_le_rpow (by positivity) ?_ g.γ_pos.le
      rw [div_le_iff₀ (by linarith)]
      exact max_le h7 (g.one_le hsm)
    calc _ ≤ lowCost M Z k K * A r * δ ^ γ :=
          mul_le_mul_of_nonneg_left h8 (mul_nonneg (n.lowCost_nonneg hK) hA.le)
      _ = lowCost M Z k K * δ ^ γ * A r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₆ hA.le
  · rw [← mul_div_assoc, cost_le] at hcost
    exact g.control hK hB hp hw hc hs hcost hδ hδ1 hsm h₁ h₂ h₃ h₄ _

/-- **The returns** of L:mix-shell-ends over [-h r, h r]. -/
lemma returns (hK : 0 ≤ K) (hh : 0 < h) (hh1 : h ≤ 1) (hsm : s₀ ≤ h * r)
    (hN : K * A r ^ 2 ≤ N) (h₁ : (2 * (R * h ^ α₀)) ^ 2 ≤ η)
    (h₂ : C * (4 * pieceCost M f γ W Z k K 1) * (2 * (R * h ^ α₀)) ≤ η)
    (h₃ : (2 * C * W + M * (Z * (1 / h) ^ κ + Real.log (3 + K / h)) ^ k) * (R * h ^ α₀) ≤ η)
    (h₄ : (2 * C * W + M * (Z * (1 / h) ^ κ + Real.log (3 + K / h)) ^ k) * (R * h ^ α₀) ≤ 1)
    (h₅ : lowCost M Z k K * (2 * h) ^ γ ≤ η) :
    Returns Y o (rawSpeed X) (r / X.α) (A r ^ 2) (A r / X.d) K h η := by
  intro i hi a c ha hc hta htc
  have n := g.near
  have hr := n.r
  have hr0 : 0 < r := by linarith
  have hA : 0 < A r := by linarith [n.A]
  have hα := X.pos
  have hW := g.W_two
  have hs1 := g.one_le hsm
  have hhr : h * r ≤ r := mul_le_of_le_one_left hr0.le hh1
  have ea : X.α * time a = -(h * r) := by rw [hta]; field_simp
  have ec : X.α * time c = h * r := by rw [htc]; field_simp
  have hage : ageBetween X a c = 2 * (h * r) := by
    have : ageBetween X a c = X.α * time c - X.α * time a := mul_sub _ _ _
    rw [this, ea, ec]; ring
  have hWr : 2 * (h * r) ≤ W * (h * r) := mul_le_mul_of_nonneg_right hW (by linarith)
  have hiN : |(i:ℝ)| ≤ N := le_trans hi hN
  have hm : h * r ≤ W * max (h * r) r := by
    calc h * r ≤ 1 * r := by linarith
      _ ≤ W * max (h * r) r := mul_le_mul (by linarith) (le_max_right _ _) hr0.le (by linarith)
  have hAs : 0 < A (h * r) := by linarith [g.A_one hsm]
  have hAA : A r ^ 2 ≤ 1 / h * A (h * r) ^ 2 :=
    (g.grow hsm hhr ((one_le_div hh).2 hh1) (by rw [← mul_assoc]; field_simp; exact le_rfl)).2
  have hqs : 0 < qs := by
    refine lt_of_le_of_lt ?_ (g.width _ hsm)
    have := g.B₀_two
    positivity
  obtain ⟨q, hq, hcost⟩ := g.connect (s := h * r) (G := 0) (l := K / h) (x := i) (y := i) hsm
    (hhr.trans g.r_le) ha hc ⟨by rw [ea]; linarith, by rw [ec]; exact hm, by rw [hage]; exact hWr⟩
    (by rw [hage]; nlinarith) le_rfl hiN hiN (by simp) (by simpa using hqs)
    (by
      rw [max_self]
      calc |(i:ℝ)| ≤ K * A r ^ 2 := hi
        _ ≤ K * (1 / h * A (h * r) ^ 2) := mul_le_mul_of_nonneg_left hAA hK
        _ = _ := by ring)
    (by rw [hage]; linarith)
  have hshort := g.shrink hh hh1 hsm
  rw [budget_short hr0 hh hh1] at hcost
  simp only [zero_mul, add_zero, one_pow, mul_one] at hcost
  let Q := 2 * C * W + M * (Z * (1 / h) ^ κ + Real.log (3 + K / h)) ^ k
  have hQ : 0 ≤ Q := by
    have h₁ := g.C_one; have h₂ := g.M_one; have h₃ := g.Z_one
    have h₄ : 0 ≤ Real.log (3 + K / h) := Real.log_nonneg (by
      have : 0 ≤ K / h := by positivity
      linarith)
    simp only [Q]; positivity
  have hcost' : historyCost X q ≤ Q * (R * h ^ α₀) * A r := by
    calc _ ≤ Q * A (h * r) := hcost
      _ ≤ Q * (R * h ^ α₀ * A r) := mul_le_mul_of_nonneg_left hshort hQ
      _ = _ := by ring
  obtain ⟨⟨hqv, rfl, rfl⟩, hqs', hqf⟩ := hq
  have hT : |X.α * time q.first| ≤ 1 * r := by
    rw [ea, abs_neg, abs_of_pos (by linarith)]; linarith
  have hT' : |X.α * time q.last| ≤ 1 * r := by
    rw [ec, abs_of_pos (by linarith)]; linarith
  have hw := window_of (X := X) (W := W) (T := 1) (by linarith) hr0.le zero_le_one hT hT'
  have hc₀ := on_first hqv
  have hs₀ : |(q.site q.first:ℝ)| ≤ K * A r ^ 2 := by rw [at_first hqv, hqs']; exact hi
  have hlow := n.low hK hqv hw hc₀ hs₀
  have hθ : max (ageBetween X q.first q.last) 1 / r = 2 * h := by
    rw [hage, max_eq_left (by linarith)]; field_simp
  rw [hθ] at hlow
  refine ⟨q, ⟨⟨hqv, rfl, rfl⟩, hqs', hqf⟩, ?_, fun e he => ?_⟩
  · rw [abs_le, ← mul_div_assoc, ← neg_div, le_cost, cost_le]
    refine ⟨le_trans (neg_le_neg ?_) hlow, hcost'.trans (mul_le_mul_of_nonneg_right h₃ hA.le)⟩
    calc _ = lowCost M Z k K * (2 * h) ^ γ * A r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₅ hA.le
  · have hsm2 : s₀ ≤ 2 * (h * r) := by linarith
    have h7 := n.motion (h := 2 * (h * r)) (q := 2 * (R * h ^ α₀)) hK zero_le_one hqv hw hc₀ hs₀
      (hcost'.trans (mul_le_mul_of_nonneg_right h₄ hA.le)) hc₀ he he.2.1 (g.s₀_ge.trans hsm2)
      (g.scale _ hsm2) (g.width _ hsm2)
      ((by
        rw [← hage]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (time_mono he.2.2) _) hα.le))
      ((g.grow hsm (by linarith) one_le_two le_rfl).1.trans (by linarith)) h₁ h₂
    rw [at_first hqv, hqs'] at h7
    exact h7

end

end Field

end TetrominoDeposition.Mix.Radii
