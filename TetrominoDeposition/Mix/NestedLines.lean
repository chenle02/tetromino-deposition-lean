/-
Le Chen. L:mix-a49, the convex cost Φ. A line that supports Φ at the velocity of a whole path
is below Φ on each piece, and at most half of it on a piece that is B₀ times faster. So the
pieces cost more than the whole by half of the cost of a fast piece. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NestedPowersTarget
public import TetrominoDeposition.Mix.ScoreSticky
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Nested

open Ages (Diagram)
open Shells.Variables (kappa)

universe v

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {lam : ℝ}

lemma shape_scale (lam x : ℝ) {h : ℝ} (hh : 0 < h) :
    costShape X lam h x = h * costShape X lam 1 (x / h) := by
  unfold costShape
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hh.le, ← image_smul, image_image]
  congr 1
  refine image_congr fun p _ => ?_
  simp only [smul_eq_mul]
  field_simp

/-- Φ(1,·) is even, and it increases with the absolute value. -/
lemma shape_mono (hl : 0 < lam) {w w' : ℝ} (h : |w| ≤ |w'|) :
    costShape X lam 1 w ≤ costShape X lam 1 w' := by
  obtain ⟨-, hlip, hs, -⟩ := sticky_speed X
  have hcont : Continuous X.speed :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun u w => by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]; exact hlip u w).continuous
  have hb : BddAbove ((fun p => p * w' - 1 * kappa X.speed p) '' Icc (-lam) lam) :=
    isCompact_Icc.bddAbove_image (by unfold kappa; fun_prop)
  refine csSup_le ((nonempty_Icc.2 (by linarith)).image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  have h1 : p * w ≤ |p| * |w'| := (le_abs_self _).trans
    ((abs_mul p w).trans_le (mul_le_mul_of_nonneg_left h (abs_nonneg p)))
  obtain ⟨q, hq, e₁, e₂⟩ : ∃ q ∈ Icc (-lam) lam, q * w' = |p| * |w'| ∧ X.speed q = X.speed p := by
    have hp' := abs_le.2 hp
    have e : X.speed |p| = X.speed p := by
      rcases abs_choice p with e | e <;> rw [e]
      exact (hs p).1
    rcases le_total 0 w' with h0 | h0
    · exact ⟨|p|, ⟨by linarith [abs_nonneg p], hp'⟩, by rw [abs_of_nonneg h0], e⟩
    · exact ⟨-|p|, ⟨by linarith, by linarith [abs_nonneg p]⟩, by rw [abs_of_nonpos h0]; ring,
        ((hs _).1).trans e⟩
  refine le_trans ?_ (le_csSup hb ⟨q, hq, rfl⟩)
  simp only [kappa, e₁, e₂]
  linarith

/-- What the proofs use of E:mix-54, at the cutoff velocity Q. -/
structure ShapeOk (X : Diagram S) (lam Q B₀ C t₁ : ℝ) (m : ℕ) : Prop where
  nonneg : ∀ h x : ℝ, 0 ≤ h → 0 ≤ costShape X lam h x
  anti : ∀ h h' x : ℝ, 0 ≤ h → h ≤ h' → costShape X lam h' x ≤ costShape X lam h x
  split : ∀ h₁ h h₃ x₁ x x₃ T z : ℝ, 0 ≤ h₁ → 0 < h → 0 ≤ h₃ → T = h₁ + h + h₃ →
    z = x₁ + x + x₃ → B₀ * (|z| / T) < Q → B₀ * (|z| / T) ≤ |x| / h →
      costShape X lam T z + costShape X lam h x / 2 ≤
        costShape X lam h₁ x₁ + costShape X lam h x + costShape X lam h₃ x₃ ∧
      costShape X lam T z * h ≤ T * costShape X lam h x
  low : ∀ h A x : ℝ, t₁ ≤ h → IsScale X h A → B₀ * (A ^ 2 / h) < Q → A ^ 2 ≤ |x| →
    A * (|x| / A ^ 2) ≤ C * costShape X lam h x
  high : ∀ h A x : ℝ, t₁ ≤ h → IsScale X h A → B₀ * (A ^ 2 / h) < Q → B₀ * (|x| / h) < Q →
    costShape X lam h x ≤ C * A * (1 + |x| / A ^ 2) ^ m

/-- A supporting line of Φ(1,·) is below Φ(h,·) after the change of units, also at h = 0. -/
lemma line_below {c p : ℝ} (hc : ∀ w, c + p * w ≤ costShape X lam 1 w)
    (hz : ∀ h x, 0 ≤ h → costShape X lam h x ≤ costShape X lam 0 x) {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    h * c + p * x ≤ costShape X lam h x := by
  have pos : ∀ h, 0 < h → h * c + p * x ≤ costShape X lam h x := fun h hh => by
    rw [shape_scale lam x hh]
    calc h * c + p * x = h * (c + p * (x / h)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hc _) hh.le
  rcases hh.eq_or_lt with rfl | hh
  · rw [zero_mul, zero_add]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h0 : 0 < δ / (|c| + 1) := by positivity
    have h1 := (pos _ h0).trans (hz _ x h0.le)
    have h2 : -δ ≤ δ / (|c| + 1) * c := by
      have h3 : δ / (|c| + 1) * |c| ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg c]
      nlinarith [neg_abs_le c]
    linarith
  · exact pos h hh

theorem shape_ok (H : UniformSupportLines.{v}) : ∃ (B₀ C t₁ : ℝ) (m : ℕ), 2 ≤ B₀ ∧ 1 ≤ C ∧
    1 ≤ t₁ ∧ 1 ≤ m ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (rs B lam : ℝ), t₁ ≤ rs →
      IsScale X rs B → Supports X (B ^ 2 / rs) lam →
        ShapeOk X lam (B ^ 2 / rs) B₀ C t₁ m := by
  obtain ⟨B₀, C, t₁, m, hB₀, hC, ht₁, hm, H⟩ := H
  refine ⟨B₀, C, t₁, m, hB₀, hC, ht₁, hm, fun S _ X rs B lam hr hB hl => ?_⟩
  obtain ⟨⟨hl0, -⟩, hcut, -, -, hnn, hdec, -, hline, hsc⟩ := H S X rs B lam hr hB hl
  refine ⟨hnn, fun h h' x h₁ h₂ => hdec h h' x h₁ h₂, ?_,
    fun h A x h₁ h₂ h₃ => (hsc h A h₁ h₂ h₃ x).1, fun h A x h₁ h₂ h₃ h₄ => ?_⟩
  · intro h₁ h h₃ x₁ x x₃ T z hh₁ hh hh₃ hT hz hq hfast
    have hT0 : 0 < T := by linarith
    have e : |z / T| = |z| / T := by rw [abs_div, abs_of_pos hT0]
    have e' : |x / h| = |x| / h := by rw [abs_div, abs_of_pos hh]
    obtain ⟨⟨p, hp⟩, hhalf⟩ := hline (z / T) (by rwa [e])
    let c := costShape X lam 1 (z / T) - p * (z / T)
    have hc : ∀ w, c + p * w ≤ costShape X lam 1 w := fun w => by
      have := hp w
      simp only [c]; linarith
    have hz0 : ∀ h x, 0 ≤ h → costShape X lam h x ≤ costShape X lam 0 x :=
      fun h x hh => hdec 0 h x le_rfl hh
    have l₁ := line_below hc hz0 hh₁ x₁
    have l₃ := line_below hc hz0 hh₃ x₃
    have l₂ : h * c + p * x ≤ costShape X lam h x / 2 := by
      have h1 := (hhalf p (Filter.Eventually.of_forall hp) (x / h)).2 (by rwa [e, e'])
      rw [shape_scale lam x hh, mul_div_assoc]
      calc h * c + p * x = h * (c + p * (x / h)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by simp only [c]; linarith) hh.le
    have l₀ : costShape X lam T z = T * c + p * z := by
      rw [shape_scale lam z hT0]
      simp only [c]
      field_simp
      ring
    refine ⟨?_, ?_⟩
    · rw [l₀, hT, hz]; linarith
    · have h1 : costShape X lam 1 (z / T) ≤ costShape X lam 1 (x / h) := by
        refine shape_mono hl0 ?_
        rw [e, e']
        refine le_trans (le_mul_of_one_le_left (by positivity) (by linarith)) hfast
      rw [shape_scale lam z hT0, shape_scale lam x hh]
      calc T * costShape X lam 1 (z / T) * h = T * h * costShape X lam 1 (z / T) := by ring
        _ ≤ T * h * costShape X lam 1 (x / h) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
  · have h0 : 0 < h := by linarith
    have hx : |x| ≤ B ^ 2 / rs * h := by
      rw [← div_le_iff₀ h0]
      exact (le_mul_of_one_le_left (by positivity) (by linarith)).trans h₄.le
    rw [(hcut h x h0 hx).2]
    exact (hsc h A h₁ h₂ h₃ x).2 h₄

/-- The scale does not decrease in the age. -/
lemma scale_le {s t A B : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hA : IsScale X s A)
    (hB : IsScale X t B) : A ≤ B := by
  by_contra hn
  have hlt : B < A := not_le.1 hn
  have hB0 : 0 < B := by linarith [hB.1]
  have hA0 : 0 < A := by linarith
  have hr : B / A ≤ 1 := (div_le_one hA0).2 hlt.le
  have h := (sticky_speed X).1.2 (mem_univ (1 / B)) (mem_univ 0) (div_nonneg hB0.le hA0.le)
    (sub_nonneg.2 hr) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at h
  rw [show B / A * (1 / B) = 1 / A by field_simp] at h
  have e1 := hA.2
  have e2 := hB.2
  have hpos : 0 ≤ X.speed (1 / A) - X.speed 0 := by
    by_contra hneg
    nlinarith [mul_nonneg hs (not_le.1 hneg |>.le |> neg_nonneg.2)]
  have h1 : A ≤ B / A * B := by
    calc A = s * (X.speed (1 / A) - X.speed 0) := e1.symm
      _ ≤ t * (B / A * (X.speed (1 / B) - X.speed 0)) :=
        mul_le_mul hst (by linarith) hpos (hs.trans hst)
      _ = B / A * (t * (X.speed (1 / B) - X.speed 0)) := by ring
      _ = _ := by rw [e2]
  rw [div_mul_eq_mul_div, le_div_iff₀ hA0] at h1
  nlinarith

/-- The accuracy ε is so small that a fast piece still pays. -/
lemma fast_piece {ε J F F₁ F₂ F₃ E T h : ℝ} (hJ : 1 ≤ J) (hε : 0 < ε) (hε' : ε ≤ 1 / (40 * J))
    (hF₂ : 0 ≤ F₂) (hh : 0 < h) (hT : T ≤ J * h)
    (hpay : (1 - ε) * (F₁ + F₂ + F₃) ≤ (1 + ε) * F + E) (hsplit : F + F₂ / 2 ≤ F₁ + F₂ + F₃)
    (hmono : F * h ≤ T * F₂) : F₂ ≤ 3 * E := by
  have h1 : F ≤ J * F₂ := by
    refine le_of_mul_le_mul_right (hmono.trans ?_) hh
    calc T * F₂ ≤ J * h * F₂ := mul_le_mul_of_nonneg_right hT hF₂
      _ = _ := by ring
  have h2 : ε * J ≤ 1 / 40 := by
    calc ε * J ≤ 1 / (40 * J) * J := mul_le_mul_of_nonneg_right hε' (by linarith)
      _ = 1 / 40 := by field_simp
  have h3 : ε ≤ 1 / 40 := (le_mul_of_one_le_right hε.le hJ).trans h2
  have h4 : ε * F ≤ 1 / 40 * F₂ := by
    calc ε * F ≤ ε * (J * F₂) := mul_le_mul_of_nonneg_left h1 hε.le
      _ = ε * J * F₂ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hF₂
  have h5 := mul_le_mul_of_nonneg_left hsplit (show 0 ≤ 1 - ε by linarith)
  have h6 : ε * F₂ ≤ 1 / 40 * F₂ := mul_le_mul_of_nonneg_right h3 hF₂
  nlinarith

end TetrominoDeposition.Mix.Nested
