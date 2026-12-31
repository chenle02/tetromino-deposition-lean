/-
Le Chen. Towards L:mix-tilt: the two bounds on the probability of a high
value of one block. The first is the tail of L:mix-a33. For the second the starts of the cell
are reached from one site by the joins L:mix-a36, so that the block is a part of a longer path
from that site. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.TiltedCell
public import TetrominoDeposition.Mix.PathCostTarget
public import TetrominoDeposition.Mix.JoinsTarget
import TetrominoDeposition.Mix.TiltedPath
import TetrominoDeposition.Mix.TiltedTail
import TetrominoDeposition.Mix.PathShort
import TetrominoDeposition.Ages.SlabScore
import TetrominoDeposition.Shells.HistoryJoin.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix.TiltedMean

open Ages (Diagram)
open Graphical Cell
open PathMotion (runs gain physical_mono runs_score)
open TiltedVariance (cost_gain)
open Shells.HistoryJoin (pull_bad)

universe v

/-- The tail of a block, from L:mix-a33. -/
lemma high_tail (hT : UniformCostTilted.{v}) {P : ℝ} (hP : 0 ≤ P) :
    ∃ U t₁ : ℝ, 1 ≤ U ∧ 1 ≤ t₁ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S)
      (r A u l m η e z b : ℝ), t₁ ≤ r → IsScale X r A → |u| ≤ P → 1 ≤ l → l ≤ m → 0 ≤ η → η ≤ 1 →
        η * m ≤ l → 0 ≤ e → 1 ≤ b →
          X.law.real (high X (u / A) (η / A) (η * m * A ^ 2) (m * A) e (l * r) z
            (U + U * b / m)) ≤ Real.exp (-b) := by
  obtain ⟨U, V, t₁, hU, -, ht₁, hT⟩ := hT P hP
  refine ⟨U, t₁, hU, ht₁, ?_⟩
  intro S _ X r A u l m η e z b hr hA hu hl hlm hη hη₁ hηm he hb
  have := X.prob
  have hA₀ : 0 < A := by linarith [hA.1]
  have hm : 0 < m := by linarith
  have h := (hT S X r A e b l hr hA he hb hl).1 1 z le_rfl
  rw [Real.log_one, add_zero, mul_one] at h
  refine (measureReal_mono ?_).trans h
  rintro ω ⟨cs, x, y, q, hq, hy, hF⟩ hpay
  have h₁ := (hpay cs x y q hq (hy.trans (by
    rw [one_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hηm (sq_nonneg A)) two_pos.le))
      u hu).1
  rw [lt_div_iff₀ (by positivity)] at hF
  have h₂ := mul_le_mul_of_nonneg_right h₁ hA₀.le
  have e₁ : (u * ((x:ℝ) - y) / A ^ 2 - pathCost X (l * r) q / A) * A =
      value X (u / A) (l * r) x y q := by
    rw [cost_gain, value]; field_simp; ring
  have e₂ : (U * (l + b) - |(x:ℝ) - y| / A ^ 2) * A = U * (l + b) * A - |(x:ℝ) - y| / A := by
    field_simp
  rw [e₁, e₂] at h₂
  have h₃ : η / A * |(x:ℝ) - y| ≤ |(x:ℝ) - y| / A := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hη₁) hA₀.le
  have h₄ : (U + U * b / m) * (m * A) = U * (m + b) * A := by field_simp
  have h₅ : U * (l + b) * A ≤ U * (m + b) * A := by gcongr
  linarith

variable {S : Type*} [MeasurableSpace S] {X : Diagram S}

/-- Every path has a value of at most the tilted score of its start. -/
lemma value_le {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) {e t : ℝ} (he : 0 ≤ e)
    (ht : 0 ≤ t) (w : ℝ) {cs : List ℤ} {x y q : ℤ} (h : runs X ω e (e + t) cs x y q) :
    value X w t x y q ≤ X.score e t w y ω - t * X.speed 0 := by
  obtain ⟨k, hk, k', hk', hq⟩ := runs_score X hn he ht h
  have h₁ : X.HasScore e t w x y ω (X.d * k' - X.drift * t + w * ((x:ℝ) - y)) := ⟨k', hk', rfl⟩
  have h₂ := h₁.le_score hn hd
  have h₃ : X.d * (k:ℝ) = X.d * k' := by linarith
  have h₄ : X.d * (q:ℝ) ≤ X.d * k := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) X.d_pos.le
  rw [value, gain]
  linarith

/-- The tilted score, less t g, is the value of a path. -/
lemma value_best {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) {e t : ℝ} (he : 0 ≤ e)
    (ht : 0 ≤ t) (w : ℝ) (y : ℤ) : ∃ (cs : List ℤ) (x q : ℤ), runs X ω e (e + t) cs x y q ∧
      X.score e t w y ω - t * X.speed 0 = value X w t x y q := by
  obtain ⟨x, k, hk, hq⟩ := X.score_winner hn hd e t w y
  obtain ⟨cs, k', hr, hk', -⟩ := TiltedVariance.score_runs X hn he ht (x := x) (y := y)
    (q := X.d * k - X.drift * t) ⟨k, hk, by ring⟩
  refine ⟨cs, x, k', hr, ?_⟩
  rw [hq, value, gain]
  linarith

/-- A connection is a path of the half-open interval. -/
lemma connects_run {ω : S} {e f K : ℝ} (hef : e ≤ f) {x y : ℤ} (h : Connects X e f x y K ω) :
    ∃ (cs : List ℤ) (q : ℤ), runs X ω e f cs y x q ∧ -K ≤ gain X (f - e) q := by
  have hle := physical_mono X hef
  obtain ⟨q, V, ⟨z, r, p, U, W, ⟨cs, h₁, -⟩, ⟨cs', h₂, -⟩, rfl, -⟩, hK⟩ :=
    h (Ioc (X.physical e) (X.physical f)) Ioo_subset_Ioc_self Ioc_subset_Icc_self
  have e₁ : Ioc (X.physical e) (X.physical f) ∩ Ioi (X.physical e) =
      Ioc (X.physical e) (X.physical f) := by
    ext t
    exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
  rw [e₁] at h₁
  have e₀ : Ioc (X.physical e) (X.physical f) ∩ {X.physical e} = ∅ := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨h, -⟩, rfl⟩
    exact lt_irrefl _ h
  rw [e₀, ← Ioc_self (X.physical e)] at h₂
  obtain ⟨rfl, rfl⟩ := empty_run h₂
  refine ⟨cs, r, h₁, ?_⟩
  rw [add_zero] at hK
  rw [gain]
  linarith

/-- If one site is connected to all starts of the cell, a high value of the block gives a high
score of that site at one of the tilts u ± η. -/
lemma high_start {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    {e r l g m A u η P C c z b₀ : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r) (hl : 0 ≤ l) (hg : 1 ≤ g)
    (hm : 0 < m) (hA : 1 ≤ A) (hu : |u| ≤ P) (hη : 0 ≤ η) (hη₁ : η ≤ 1) {y₀ : ℤ}
    (hz : |(y₀:ℝ) - z| ≤ 1) (hc : c / 2 ≤ g * A ^ 2)
    (hj : ∀ y : ℤ, |(y:ℝ) - z| ≤ c / 2 →
      Connects X (e + l * r) (e + l * r + g * r) y₀ y (C * g * A) ω)
    (h : ω ∈ high X (u / A) (η / A) c (m * A) e (l * r) z b₀) :
    ∃ σ : ℝ, (σ = η ∨ σ = -η) ∧ A * (m * b₀ - (2 * (P + 1) + C) * g) <
      X.score e ((l + g) * r) ((u + σ) / A) y₀ ω - (l + g) * r * X.speed 0 := by
  obtain ⟨cs, x, y, q, hq, hy, hF⟩ := h
  have hA₀ : 0 < A := by linarith
  have hlr : 0 ≤ l * r := mul_nonneg hl hr
  have hgr : 0 ≤ g * r := mul_nonneg (by linarith) hr
  rw [lt_div_iff₀ (by positivity)] at hF
  obtain ⟨cs', k, hk, hK⟩ := connects_run (by linarith) (hj y hy)
  rw [add_sub_cancel_left] at hK
  have hrun := TiltedVariance.runs_join X (by linarith) (by linarith) hk hq
  rw [add_assoc, ← add_mul] at hrun
  obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, (σ = η ∨ σ = -η) ∧ σ * ((x:ℝ) - y) = η * |(x:ℝ) - y| := by
    rcases abs_choice ((x:ℝ) - y) with h | h
    · exact ⟨η, .inl rfl, by rw [h]⟩
    · exact ⟨-η, .inr rfl, by rw [h]; ring⟩
  refine ⟨σ, hσ, lt_of_lt_of_le ?_
    (value_le hn hd he (mul_nonneg (by linarith) hr) ((u + σ) / A) hrun)⟩
  have h₀ : value X ((u + σ) / A) ((l + g) * r) x y₀ (q + k) =
      value X ((u + σ) / A) (l * r) x y q + value X ((u + σ) / A) (g * r) y y₀ k := by
    rw [add_mul l g r]
    exact value_add X _ (l * r) (g * r) x y₀ y q k
  rw [h₀]
  have hσ₁ : |σ| ≤ 1 := by
    rcases hσ with rfl | rfl
    · rwa [abs_of_nonneg hη]
    · rwa [abs_neg, abs_of_nonneg hη]
  have h₁ : value X ((u + σ) / A) (l * r) x y q =
      value X (u / A) (l * r) x y q + η / A * |(x:ℝ) - y| := by
    unfold value
    calc _ = u / A * ((x:ℝ) - y) + gain X (l * r) q + σ * ((x:ℝ) - y) / A := by ring
      _ = _ := by rw [hσx]; ring
  have h₂ : |(y:ℝ) - y₀| ≤ 2 * g * A ^ 2 := by
    have h₃ := abs_sub_le (y:ℝ) z y₀
    rw [abs_sub_comm z] at h₃
    nlinarith
  have h₃ : -(2 * (P + 1) * g * A) ≤ (u + σ) / A * ((y:ℝ) - y₀) := by
    have h₄ : |(u + σ) / A * ((y:ℝ) - y₀)| ≤ (P + 1) / A * (2 * g * A ^ 2) := by
      rw [abs_mul, abs_div, abs_of_pos hA₀]
      have hP : 0 ≤ P := (abs_nonneg u).trans hu
      have h₅ : |u + σ| ≤ P + 1 := (abs_add_le _ _).trans (add_le_add hu hσ₁)
      gcongr
    have e₁ : (P + 1) / A * (2 * g * A ^ 2) = 2 * (P + 1) * g * A := by field_simp
    rw [e₁] at h₄
    exact (abs_le.1 h₄).1
  have h₄ : value X ((u + σ) / A) (g * r) y y₀ k =
      (u + σ) / A * ((y:ℝ) - y₀) + gain X (g * r) k := rfl
  rw [h₁, h₄]
  linarith

/-- The probability of a high value of the block, from the joins and the scores at u ± η. -/
lemma high_joined {e r l A u η P C c z b₀ β s : ℝ} {g : ℕ} {m : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r)
    (hl : 0 ≤ l) (hg : 1 ≤ g) (hm : 0 < m) (hA : 1 ≤ A) (hu : |u| ≤ P) (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hc : c ≤ g * A ^ 2)
    (hj : ∀ f z₁ z₂ : ℝ, 0 ≤ f → |z₁ - z₂| ≤ g * A ^ 2 →
      X.law.real (joinsBins X f (f + g * r) A (C * g * A) z₁ z₂)ᶜ ≤ β)
    (hs : ∀ (y : ℤ) (σ : ℝ), |σ| = η →
      X.law.real {ω | A * (m * b₀ - (2 * (P + 1) + C) * g) <
        X.score e ((l + g) * r) ((u + σ) / A) y ω - (l + g) * r * X.speed 0} ≤ s) :
    X.law.real (high X (u / A) (η / A) c (m * A) e (l * r) z b₀) ≤ 3 * (g * β) + 2 * s := by
  have := X.prob
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hA₂ : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have hβ : 0 ≤ β := measureReal_nonneg.trans (hj 0 0 0 le_rfl (by simp; positivity))
  let y₀ : ℤ := round z
  have hy₀ : |(y₀:ℝ) - z| ≤ 1 := by
    rw [abs_sub_comm]; exact (abs_sub_round z).trans (by norm_num)
  let I : Finset ℤ := Finset.Icc (-(g:ℤ)) g
  have hI : (I.card : ℝ) ≤ 3 * g := by
    have h₁ : I.card = 2 * g + 1 := by simp only [I, Int.card_Icc]; omega
    rw [h₁]; push_cast; linarith
  let J : ℤ → Set S := fun i =>
    (joinsBins X (e + l * r) (e + l * r + g * r) A (C * g * A) (z + i * A ^ 2) z)ᶜ
  let T : ℝ → Set S := fun σ => {ω | A * (m * b₀ - (2 * (P + 1) + C) * g) <
    X.score e ((l + g) * r) ((u + σ) / A) y₀ ω - (l + g) * r * X.speed 0}
  have h₁ : X.law.real (high X (u / A) (η / A) c (m * A) e (l * r) z b₀) ≤
      X.law.real ((⋃ i ∈ I, J i) ∪ (T η ∪ T (-η))) := by
    refine pull_bad (.id X.law) ?_
    filter_upwards [TiltedVariance.ready X] with ω hω hbad
    by_contra hnot
    obtain ⟨hnJ, hnT⟩ := not_or.1 hnot
    obtain ⟨σ, hσ, hlt⟩ := high_start hω.1 hω.2 he hr hl hg' hm hA hu hη hη₁ hy₀
      (by nlinarith) (fun y hy => by
        obtain ⟨i, hi⟩ := near_cell (by linarith : 0 < A ^ 2) z y
        have hiI : i ∈ I := by
          have h₂ : |(i:ℝ)| * A ^ 2 ≤ g * A ^ 2 := by
            have h₃ : (i:ℝ) * A ^ 2 = ((y:ℝ) - z) - ((y:ℝ) - (z + i * A ^ 2)) := by ring
            have h₄ : |(i:ℝ) * A ^ 2| ≤ c / 2 + A ^ 2 / 2 := by
              rw [h₃]; exact (abs_sub _ _).trans (add_le_add hy hi)
            rw [abs_mul, abs_of_pos (by linarith : 0 < A ^ 2)] at h₄
            nlinarith
          have h₃ : |i| ≤ (g:ℤ) := by
            exact_mod_cast le_of_mul_le_mul_right h₂ (by linarith)
          exact Finset.mem_Icc.2 (abs_le.1 h₃)
        have hgood : ω ∉ J i := fun h => hnJ (mem_biUnion (Finset.mem_coe.2 hiI) h)
        exact (not_not.1 hgood) y₀ y (hy₀.trans hA₂) (hi.trans (by linarith))) hbad
    rcases hσ with rfl | rfl
    · exact hnT (.inl hlt)
    · exact hnT (.inr hlt)
  have h₂ : X.law.real (⋃ i ∈ I, J i) ≤ 3 * (g * β) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ β
      fun i hi => hj _ _ _ (by positivity) ?_).trans ?_)
    · rw [add_sub_cancel_left, abs_mul, abs_of_pos (by linarith : 0 < A ^ 2)]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      exact_mod_cast abs_le.2 (Finset.mem_Icc.1 hi)
    · rw [nsmul_eq_mul]
      calc _ ≤ 3 * g * β := mul_le_mul_of_nonneg_right hI hβ
        _ = _ := by ring
  have h₃ := hs y₀ η (abs_of_nonneg hη)
  have h₄ := hs y₀ (-η) (by rw [abs_neg, abs_of_nonneg hη])
  refine h₁.trans ((measureReal_union_le _ _).trans ((add_le_add h₂
    ((measureReal_union_le _ _).trans (add_le_add h₃ h₄))).trans (by linarith)))

end TetrominoDeposition.Mix.TiltedMean
