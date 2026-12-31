/-
Le Chen. Proof: the facts about the cost function and the scale that the
exit estimate of L:mix-a59 uses, with all constants before the space. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.InsideTarget
public import TetrominoDeposition.Mix.PathCostTarget
public import TetrominoDeposition.Mix.CostTarget
import TetrominoDeposition.Mix.ScoreSticky
import TetrominoDeposition.Shells.Interior.ExitLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Interior

open Ages (Diagram)
open Shells.Dual (phi values)
open Shells.Variables (kappa)

universe v

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

lemma kappa_nn (p : ℝ) : 0 ≤ kappa X.speed p := by
  obtain ⟨hc, -, he, -⟩ := sticky_speed X
  have h := hc.2 (mem_univ p) (mem_univ (-p)) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, (he p).1] at h
  rw [show 1/2*p + 1/2*(-p) = 0 by ring] at h
  unfold kappa
  linarith

lemma kappa_part {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) (p : ℝ) :
    kappa X.speed (e * p) ≤ e * kappa X.speed p := by
  have h := (sticky_speed X).1.2 (mem_univ p) (mem_univ 0) h0 (sub_nonneg.2 h1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at h
  unfold kappa
  linarith

variable {X}

/-- The scale grows with the age. -/
lemma scale_grows {s t A B : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hA : IsScale X s A)
    (hB : IsScale X t B) : A ≤ B := by
  by_contra hn
  have hlt : B < A := not_le.1 hn
  have hB0 : 0 < B := by linarith [hB.1]
  have hA0 : 0 < A := by linarith
  have h := kappa_part X (div_nonneg hB0.le hA0.le) ((div_le_one hA0).2 hlt.le) (1 / B)
  rw [show B / A * (1 / B) = 1 / A by field_simp] at h
  have e1 : s * kappa X.speed (1 / A) = A := hA.2
  have e2 : t * kappa X.speed (1 / B) = B := hB.2
  have h1 : A ≤ B / A * B := by
    calc A = s * kappa X.speed (1 / A) := e1.symm
      _ ≤ t * (B / A * kappa X.speed (1 / B)) :=
        mul_le_mul hst h (kappa_nn X _) (hs.trans hst)
      _ = B / A * (t * kappa X.speed (1 / B)) := by ring
      _ = _ := by rw [e2]
  rw [div_mul_eq_mul_div, le_div_iff₀ hA0] at h1
  nlinarith

/-- The properties of the cost function used for exits. -/
structure GoodShape (Φ : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ h x, 0 ≤ h → 0 ≤ Φ h x
  contract : ∀ s t x e, 0 ≤ s → s ≤ t → 0 ≤ e → e ≤ 1 → Φ t (e * x) ≤ e * Φ s x

lemma GoodShape.anti {Φ : ℝ → ℝ → ℝ} (hΦ : GoodShape Φ) {s t : ℝ} (x : ℝ) (hs : 0 ≤ s)
    (hst : s ≤ t) : Φ t x ≤ Φ s x := by
  simpa using hΦ.contract s t x 1 hs hst zero_le_one le_rfl

variable {lam : ℝ}

lemma shape_bounded (hl : 0 < lam) {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    BddAbove ((fun p => p * x - h * kappa X.speed p) '' Icc (-lam) lam) := by
  refine ⟨lam * |x|, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have h1 : p * x ≤ lam * |x| := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.2 hp) (abs_nonneg _))
  have h2 := mul_nonneg hh (kappa_nn X p)
  change p * x - h * kappa X.speed p ≤ _
  linarith

lemma shape_good (hl : 0 < lam) : GoodShape (costShape X lam) := by
  have ne : (Icc (-lam) lam).Nonempty := ⟨0, by constructor <;> linarith⟩
  refine ⟨fun h x hh => ?_, fun s t x e hs hst he he' => ?_⟩
  · refine le_csSup (shape_bounded hl hh x) ⟨0, by constructor <;> linarith, ?_⟩
    simp [kappa]
  · refine csSup_le (ne.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    have h1 := mul_le_mul_of_nonneg_left (le_csSup (shape_bounded (X := X) hl hs x)
      (mem_image_of_mem _ hp)) he
    have h2 : e * s ≤ t := (mul_le_of_le_one_left hs he').trans hst
    have h3 := mul_le_mul_of_nonneg_right h2 (kappa_nn X p)
    change p * (e * x) - t * kappa X.speed p ≤ e * costShape X lam s x
    change e * (p * x - s * kappa X.speed p) ≤ e * costShape X lam s x at h1
    linarith

lemma shape_scaled {h : ℝ} (hh : 0 < h) (x : ℝ) :
    costShape X lam h x = h * costShape X lam 1 (x / h) := by
  unfold costShape
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hh.le, ← image_smul, image_image]
  congr 1
  refine image_congr fun p _ => ?_
  simp only [smul_eq_mul]
  field_simp

end OneDiagram

/-- The velocity A²/l of an age l is small against that of a fixed age, at all fractions. -/
theorem slow_scale (hr : UniformPowerRatio.{v}) : ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ ρ : ℝ, r₀ ≤ ρ → ∀ c : ℝ,
    0 < c → ∃ t₁ : ℝ, ρ ≤ t₁ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (l A B : ℝ),
      t₁ ≤ l → IsScale X l A → IsScale X ρ B → c * (A ^ 2 / l) < B ^ 2 / ρ := by
  obtain ⟨_, b, R, r₀, -, -, hb, hR, hr₀, hr⟩ := hr
  refine ⟨r₀, hr₀, fun ρ hρ c hc => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have hc' : 0 < 1 / (c * R ^ 2) := by positivity
  obtain ⟨T, hT⟩ := ((tendsto_rpow_neg_atTop (show 0 < 1 - 2 * b by linarith)).eventually
    (gt_mem_nhds hc')).exists_forall_of_atTop
  refine ⟨max ρ (ρ * T), le_max_left _ _, fun S _ X l A B hl hA hB => ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.1 hl
  have hl0 : 0 < l := by linarith
  have hB0 : 0 < B := by linarith [hB.1]
  have hA0 : 0 < A := by linarith [hA.1]
  let y := l / ρ
  have hy : 0 < y := div_pos hl0 hρ0
  have h3 := hT y ((le_div_iff₀' hρ0).2 h2)
  have h4 : A ≤ R * y ^ b * B := (div_le_iff₀ hB0).1 (hr S X ρ l B A hρ h1 hB hA).2.1
  have h5 : A ^ 2 ≤ R ^ 2 * (y * y ^ (-(1 - 2 * b))) * B ^ 2 := by
    refine (pow_le_pow_left₀ hA0.le h4 2).trans_eq ?_
    have : y * y ^ (-(1 - 2 * b)) = (y ^ b) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
      nth_rewrite 1 [← Real.rpow_one y]
      rw [← Real.rpow_add hy]
      congr 1
      push_cast
      ring
    rw [this]
    ring
  have h6 : c * R ^ 2 * y ^ (-(1 - 2 * b)) < 1 := by
    have := (lt_div_iff₀' (show 0 < c * R ^ 2 by positivity)).1 h3
    exact this
  have e : y = l / ρ := rfl
  calc c * (A ^ 2 / l) ≤ c * (R ^ 2 * (y * y ^ (-(1 - 2 * b))) * B ^ 2 / l) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h5 hl0.le) hc.le
    _ = c * R ^ 2 * y ^ (-(1 - 2 * b)) * (B ^ 2 / ρ) := by
        nth_rewrite 1 [e]
        field_simp
    _ < 1 * (B ^ 2 / ρ) := mul_lt_mul_of_pos_right h6 (by positivity)
    _ = _ := one_mul _

/-- E:mix-54 in the form that the exits use. -/
theorem shape_supply (hr : UniformPowerRatio.{v}) (hl : UniformSupportLines.{v}) :
    ∃ (C t₁ : ℝ) (m : ℕ), 1 ≤ C ∧ 1 ≤ t₁ ∧ ∀ ρ : ℝ, t₁ ≤ ρ → ∀ c : ℝ, 0 < c → ∃ t₂ : ℝ, ρ ≤ t₂ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (B lam : ℝ), IsScale X ρ B →
        lam * (B ^ 2 / ρ) - (X.speed lam - X.speed 0) = phi X.speed (B ^ 2 / ρ) →
          GoodShape (costShape X lam) ∧
          (∀ h x : ℝ, 0 < h →
            h * cutDual X (B ^ 2 / ρ) lam (x / h) = costShape X lam h x) ∧
          (∀ h x : ℝ, 0 < h → |x| ≤ B ^ 2 / ρ * h →
            h * phi X.speed (x / h) = costShape X lam h x) ∧
          ∀ l A : ℝ, t₂ ≤ l → IsScale X l A → c * (A ^ 2 / l) < B ^ 2 / ρ ∧
            (∀ x : ℝ, A ^ 2 ≤ |x| → A * (|x| / A ^ 2) ≤ C * costShape X lam l x) ∧
            ∀ x : ℝ, |x| ≤ c * A ^ 2 → costShape X lam l x ≤ C * A * (1 + c) ^ m := by
  obtain ⟨r₀, hr₀, hflat⟩ := slow_scale hr
  obtain ⟨B₀, C, t₁, m, hB₀, hC, ht₁, -, hl⟩ := hl
  refine ⟨C, max t₁ r₀, m, hC, ht₁.trans (le_max_left _ _), fun ρ hρ c hc => ?_⟩
  have hρ1 := (le_max_left _ _).trans hρ
  have hρ0 : 0 < ρ := by linarith
  have hk : 0 < B₀ * c + B₀ + c := by positivity
  obtain ⟨t₂, ht₂, hflat⟩ := hflat ρ ((le_max_right _ _).trans hρ) _ hk
  refine ⟨t₂, ht₂, fun S _ X B lam hB hlam => ?_⟩
  obtain ⟨⟨h0, -⟩, h2, h3, -, -, -, -, -, h9⟩ := hl S X ρ B lam hρ1 hB hlam
  have near : ∀ h x : ℝ, 0 < h → |x| ≤ B ^ 2 / ρ * h →
      h * phi X.speed (x / h) = costShape X lam h x := fun h x hh hx => (h2 h x hh hx).2.symm
  refine ⟨shape_good h0, fun h x hh => ?_, near, fun l A hl' hA => ?_⟩
  · unfold cutDual
    split_ifs with hq
    · refine near h x hh ?_
      rwa [abs_div, abs_of_pos hh, div_le_iff₀ hh] at hq
    · rw [shape_scaled hh, h3 _ (not_le.1 hq).le]
      rfl
  · have hl0 : 0 < l := by linarith
    have hA0 : 0 < A := by linarith [hA.1]
    have h10 := hflat S X l A B hl' hA hB
    have hu : 0 < A ^ 2 / l := by positivity
    have a1 : 0 < B₀ * c * (A ^ 2 / l) := by positivity
    have a2 : 0 < B₀ * (A ^ 2 / l) := by positivity
    have a3 : 0 < c * (A ^ 2 / l) := by positivity
    have h11 := h9 l A (hρ1.trans (ht₂.trans hl')) hA (by linarith)
    refine ⟨by linarith, fun x hx => (h11 x).1 hx, fun x hx => ?_⟩
    have b1 : |x| / l ≤ c * (A ^ 2 / l) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hx hl0.le
    have b2 : B₀ * (|x| / l) ≤ B₀ * c * (A ^ 2 / l) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left b1 (by linarith)
    have b3 : |x| ≤ B ^ 2 / ρ * l := (div_le_iff₀ hl0).1 (by linarith)
    rw [← near l x hl0 b3]
    refine ((h11 x).2 (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine pow_le_pow_left₀ (by positivity) ?_ m
    have := (div_le_iff₀ (show 0 < A ^ 2 by positivity)).2 hx
    linarith

section Budget

variable {S : Type*} [MeasurableSpace S] {X : Diagram S}

lemma budget_nonneg {A : ℝ → ℝ} {t₀ T u z h : ℝ} {x y : ℤ} (hu : 1 ≤ u) (hT : 0 < T) :
    0 ≤ costBudget A t₀ T u z h x y := by
  unfold costBudget
  have h1 : 0 < T / max 1 h := div_pos hT (lt_max_of_lt_left one_pos)
  have h2 : 0 ≤ min |(x:ℝ) - z| |(y:ℝ) - z| / A (max T t₀) ^ 2 :=
    div_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _)
  have := Real.log_nonneg (show 1 ≤ 2 + T / max 1 h by linarith)
  have := Real.log_nonneg (show 1 ≤ 2 + min |(x:ℝ) - z| |(y:ℝ) - z| / A (max T t₀) ^ 2 by linarith)
  linarith

lemma budget_place {A : ℝ → ℝ} {t₀ T z D : ℝ} {x y : ℤ} (hT : t₀ ≤ T) (hA : 0 < A T)
    (hD : min |(x:ℝ) - z| |(y:ℝ) - z| ≤ D * A T ^ 2) :
    Real.log (2 + min |(x:ℝ) - z| |(y:ℝ) - z| / A (max T t₀) ^ 2) ≤ Real.log (2 + D) := by
  rw [max_eq_left hT]
  have h2 : 0 ≤ min |(x:ℝ) - z| |(y:ℝ) - z| / A T ^ 2 :=
    div_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _)
  refine Real.log_le_log (by linarith) (add_le_add_right ?_ _)
  exact (div_le_iff₀ (by positivity)).2 hD

/-- On a piece of the n-th part of the duration. -/
lemma budget_piece {A : ℝ → ℝ} {t₀ T u z D n : ℝ} {x y : ℤ} (hT : t₀ ≤ T) (hT0 : 0 < T)
    (hn : 0 < n) (hA : 0 < A T) (hD : min |(x:ℝ) - z| |(y:ℝ) - z| ≤ D * A T ^ 2) :
    costBudget A t₀ T u z (T / n) x y ≤ u + Real.log (2 + n) + Real.log (2 + D) := by
  have h1 : 0 < T / n := div_pos hT0 hn
  have h2 : T / max 1 (T / n) ≤ n := by
    refine (div_le_div_of_nonneg_left hT0.le h1 (le_max_right _ _)).trans_eq ?_
    rw [div_div_cancel₀ hT0.ne']
  have h3 : 0 ≤ T / max 1 (T / n) := (div_pos hT0 (lt_max_of_lt_left one_pos)).le
  have h4 := Real.log_le_log (show 0 < 2 + T / max 1 (T / n) by linarith) (add_le_add_right h2 2)
  have h5 := budget_place hT hA hD
  unfold costBudget
  linarith

end Budget

/-- The error of E:mix-53 on every shorter interval is of the order of the full scale. -/
theorem budget_error (hr : UniformPowerRatio.{v}) (t₀ C u D : ℝ) (p : ℕ) (ht₀ : 1 ≤ t₀)
    (hC : 1 ≤ C) (hu : 1 ≤ u) (hD : 0 < D) (hp : 1 ≤ p) : ∃ E t₁ : ℝ, 0 < E ∧ t₀ ≤ t₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ), ScaleFrom X t₀ A →
        ∀ (T h z : ℝ) (x y : ℤ), t₁ ≤ T → 0 < h → h ≤ T →
          min |(x:ℝ) - z| |(y:ℝ) - z| ≤ D * A T ^ 2 →
            C * A (max h t₀) * costBudget A t₀ T u z h x y ^ p ≤ E * A T := by
  obtain ⟨a, _, R, r₀, ha, -, -, hR, -, hr⟩ := hr
  let t₁ := max t₀ r₀
  have ht₁ : 1 ≤ t₁ := ht₀.trans (le_max_left _ _)
  let L := u + Real.log (2 + t₁) + Real.log (2 + D)
  have l1 : 0 ≤ Real.log (2 + t₁) := Real.log_nonneg (by linarith)
  have l2 : 0 ≤ Real.log (2 + D) := Real.log_nonneg (by linarith)
  have hL : 0 < L := by unfold L; linarith
  have hE : 0 < (L + (p:ℝ) / a) ^ p := by positivity
  refine ⟨C * (L + (p:ℝ) / a) ^ p * R, t₁, by positivity, le_max_left _ _, ?_⟩
  intro S _ X A hA T h z x y hT hh hhT hD'
  have hT0 : t₀ ≤ T := (le_max_left _ _).trans hT
  have hTp : 0 < T := by linarith
  have pos : ∀ s, t₀ ≤ s → 0 < A s := fun s hs => by linarith [(hA s hs).1]
  have m1 : t₀ ≤ max t₁ h := (le_max_left t₀ r₀).trans (le_max_left _ _)
  have mT : max t₁ h ≤ T := max_le hT hhT
  have h0 : A (max h t₀) ≤ A (max t₁ h) :=
    scale_grows (by linarith [le_max_right h t₀])
      (max_le (le_max_right _ _) m1) (hA _ (le_max_right _ _)) (hA _ m1)
  have hx : 1 ≤ T / max t₁ h := (one_le_div (by linarith)).2 mT
  have h1 := (hr S X _ T _ _ ((le_max_right t₀ r₀).trans (le_max_left _ _)) mT (hA _ m1)
    (hA T hT0)).1
  have h2 : (T / max t₁ h) ^ a * A (max t₁ h) ≤ R * A T := by
    rw [div_le_div_iff₀ (by linarith) (pos _ m1)] at h1
    linarith
  have h3 := Shells.Interior.exit_log (S := ⟨fun _ => 0, t₁, 0, 0, 0⟩) (T := T) (h := h) ht₁ hT hhT
  have h4 : costBudget A t₀ T u z h x y ≤ L + Real.log (T / max t₁ h) := by
    have := budget_place (z := z) (x := x) (y := y) hT0 (pos T hT0) hD'
    unfold costBudget L
    dsimp only at h3
    linarith
  have h5 := Shells.Interior.exit_log_pow ha hp hL.le hx (budget_nonneg hu hTp) h4
  have hV : 0 ≤ costBudget A t₀ T u z h x y ^ p := pow_nonneg (budget_nonneg hu hTp) p
  calc C * A (max h t₀) * costBudget A t₀ T u z h x y ^ p
      ≤ C * A (max t₁ h) * ((L + (p:ℝ) / a) ^ p * (T / max t₁ h) ^ a) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h0 (by linarith)) h5 hV
          (mul_nonneg (by linarith) (pos _ m1).le)
    _ = C * (L + (p:ℝ) / a) ^ p * ((T / max t₁ h) ^ a * A (max t₁ h)) := by ring
    _ ≤ C * (L + (p:ℝ) / a) ^ p * (R * A T) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end TetrominoDeposition.Mix.Interior
