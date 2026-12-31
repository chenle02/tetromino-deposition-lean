/-
Le Chen. L:mix-repeat, the power inequality of `UniformRepeat`, from the scale (F7), the power
ratio and L:mix-cost. The factor C depends on the number k of repetitions only, and the first
age is common to all fractions, intervals, centres and sets. The measurability of the two
events, the other part of `UniformRepeat`, is not in this file. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.FilmCharge
public import TetrominoDeposition.Mix.RepeatNumbers
import TetrominoDeposition.Mix.ScoreSticky
import TetrominoDeposition.Shells.Repeat.Closure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Repeated

open Graphical (Time)
open Ages (Diagram)
open Shells.Repeat (toll toll_nonneg toll_zero toll_lip toll_near)

universe v

/-- The power inequality of `UniformRepeat`, with the quantifiers of the statement. -/
def UniformPower.{w} : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 1 ≤ C ∧
    ∀ η D D' ε : ℝ, 0 < η → 0 < D → D ≤ D' → 0 < ε → ∃ s₁ : ℝ, 1 ≤ s₁ ∧
      ∀ (S : Type w) [MeasurableSpace S] (X : Diagram S) (s A : ℝ), s₁ ≤ s → IsScale X s A →
        ∀ (e z : ℝ) (U W J : Set ℤ), 0 ≤ e → U.Nonempty → W.Nonempty →
          U ⊆ sitesNear z (D * A ^ 2) → W ⊆ sitesNear z (D * A ^ 2) →
          J.OrdConnected → U ⊆ J → W ⊆ J → J ⊆ sitesNear z (D' * A ^ 2) →
            X.law.real (joinedIn X e (e + s) U W univ (C * (η * A)))ᶜ ≤
              X.law.real (joinedIn X e (e + s) U W J (η * A))ᶜ ^ k + ε

lemma joined_raise {S : Type*} [MeasurableSpace S] (X : Diagram S) {r f K K' : ℝ}
    {U W J : Set ℤ} (h : K ≤ K') : joinedIn X r f U W J K ⊆ joinedIn X r f U W J K' := by
  intro ω hω w hw
  obtain ⟨x, hx, y, hy, cs, q, h1, h2, h3, h4⟩ := hω w hw
  exact ⟨x, hx, y, hy, cs, q, h1, h2, h3.trans h, fun r' f' m a1 a2 a3 a4 a5 i j q₁ q₂ q₃ c₁ c₂ c₃
    a6 a7 a8 a9 => (h4 r' f' m a1 a2 a3 a4 a5 i j q₁ q₂ q₃ c₁ c₂ c₃ a6 a7 a8 a9).trans h⟩

/-- The logarithms of the window of radius (M₁ + 30) s. -/
lemma window_logs {u s A M₁ : ℝ} (hs : 1 ≤ s) (hA : 1 ≤ A) (hM : 0 ≤ M₁) :
    u + Real.log (2 + s) + Real.log (2 + (M₁ + 30) * s / A ^ 2) ≤
      logSize u (2 * (M₁ + 60) + 1) s := by
  have s0 : 0 ≤ s := by linarith
  have h1 : (M₁ + 30) * s / A ^ 2 ≤ (2 * (M₁ + 60) + 1) * s :=
    (div_le_self (by positivity) (one_le_pow₀ hA)).trans
      (mul_le_mul_of_nonneg_right (by linarith) s0)
  have h2 : s ≤ (2 * (M₁ + 60) + 1) * s := le_mul_of_one_le_left s0 (by linarith)
  have h3 : 0 ≤ (M₁ + 30) * s / A ^ 2 := by positivity
  have h4 := Real.log_le_log (by linarith) (add_le_add_right h1 2)
  have h5 := Real.log_le_log (by linarith) (add_le_add_right h2 2)
  unfold logSize
  linarith

/-- The heights fit: with the unit h, the greatest height 5 k h, the long length (7 rs/β + 1) k h
and the short length d₀ h, all conditions of `power_sticky` on the constants hold. -/
lemma heights_fit {k h rs β σ v K qs ε₀ d₀ : ℝ} (hk : 1 ≤ k) (h0 : 0 < h) (hrs : 1 ≤ rs)
    (hβ : 0 < β) (hvσ : v + 50 ≤ σ) (q1 : 1 / rs ≤ qs)
    (q2 : qs ≤ 1/2) (hεk : ε₀ * k = 1/1000) (hε : 0 < ε₀) (hε' : ε₀ ≤ 1/4)
    (hd : d₀ * (β + σ) = 1/16) (hd0 : 0 < d₀) (b2 : 4/3 * rs ≤ d₀ * h) (b4 : 16 * β ≤ h)
    (b5 : 20 * K ≤ h) :
    let L := (7 * rs / β + 1) * k * h
    5 * (k * h) + h / 100 < 3 * β * L ∧ 1 ≤ 3/4 * qs * (d₀ * h) ∧
    5 * (k * h) / β ≤ 3/4 * qs * L ∧
    4 * ε₀ * (5 * (k * h) + h / 100) + 2 * K + 4 * (h / 100) ≤ h / 2 ∧
    β + β * qs / 4 * (d₀ * h) + d₀ * h * (v + 50) + 4 * (h / 100) ≤ h / 2 ∧
    L * (v + 50) + 5 * (k * h) ≤ ((7 * rs / β + 1) * k * σ + 5 * k) * h := by
  have rs0 : 0 < rs := by linarith
  have k0 : 0 < k := by linarith
  have q0 : 0 < qs := (one_div_pos.2 rs0).trans_le q1
  have hkh : h ≤ k * h := le_mul_of_one_le_left h0.le hk
  intro L
  have e : L = 7 * rs / β * (k * h) + k * h := by unfold L; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : 3 * β * L = 21 * rs * (k * h) + 3 * β * (k * h) := by rw [e]; field_simp; ring
    have h2 : k * h ≤ rs * (k * h) := le_mul_of_one_le_left (by positivity) hrs
    have h3 : 0 < 3 * β * (k * h) := by positivity
    rw [h1]; linarith
  · have h1 : 1 / rs * (4/3 * rs) ≤ qs * (d₀ * h) := mul_le_mul q1 b2 (by positivity) q0.le
    have h2 : 1 / rs * (4/3 * rs) = 4/3 := by field_simp
    rw [mul_assoc]; linarith
  · have h1 : 1 / rs * L ≤ qs * L := mul_le_mul_of_nonneg_right q1 (by positivity)
    have h2 : 1 / rs * L = 7 * (k * h / β) + 1 / rs * (k * h) := by rw [e]; field_simp
    have h3 : 0 ≤ 1 / rs * (k * h) := by positivity
    have h4 : 0 ≤ k * h / β := by positivity
    rw [mul_assoc, mul_div_assoc]; linarith
  · have h1 : ε₀ * (k * h) = h / 1000 := by rw [← mul_assoc, hεk]; ring
    have h2 : ε₀ * h ≤ h := mul_le_of_le_one_left h0.le (by linarith)
    have h3 : 4 * ε₀ * (5 * (k * h) + h / 100) = 20 * (ε₀ * (k * h)) + ε₀ * h / 25 := by ring
    rw [h3]; linarith
  · have h1 : d₀ * h * (β + σ) = h / 16 := by rw [mul_right_comm, hd]; ring
    have h2 : β * qs / 4 * (d₀ * h) ≤ β * (d₀ * h) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := mul_le_mul_of_nonneg_left q2 hβ.le
      linarith
    have h3 : d₀ * h * (v + 50) ≤ d₀ * h * σ := mul_le_mul_of_nonneg_left hvσ (by positivity)
    linarith
  · have := mul_le_mul_of_nonneg_left hvσ (by positivity : 0 ≤ L)
    have h2 : L * σ = (7 * rs / β + 1) * k * σ * h := by unfold L; ring
    linarith

/-- **The power inequality, uniform in the fraction.** -/
theorem uniformPower (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v})
    (hc : UniformCosts.{v}) : UniformPower.{v} := by
  intro k hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  -- the constants that depend on k only
  obtain ⟨ε₀, hε0, hεk⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * k = 1/1000 :=
    ⟨1/(1000*k), by positivity, by field_simp⟩
  have hε4 : ε₀ < 1/4 := by nlinarith
  obtain ⟨K, r₁, hK, hr₁, charge⟩ := uniform_charge hs hr
  obtain ⟨t₀, ht₀, hc⟩ := hc
  obtain ⟨p, r₀, -, hr₀, hc⟩ := hc ε₀ hε0 hε4
  set rs := max r₀ r₁
  have hrs1 : 1 ≤ rs := hr₁.trans (le_max_right _ _)
  have hrs0 : 0 < rs := by linarith
  obtain ⟨Cc, hCc, hc⟩ := hc rs (le_max_left _ _)
  obtain ⟨β, hβ, charge⟩ := charge rs (le_max_right _ _)
  obtain ⟨c, q, s₀, hc0, hq, hs₀, hs⟩ := hs
  set σ : ℝ := 1 + 8 * (Real.exp 1 + 1) + 50 with hσ
  have hσ1 : 1 ≤ σ := by have := Real.exp_pos 1; linarith
  set l₀ : ℝ := (7 * rs / β + 1) * k with hl₀
  have hl0 : 0 < l₀ := by positivity
  have hl1 : 1 ≤ l₀ := by
    have : 0 ≤ 7 * rs / β := by positivity
    nlinarith
  refine ⟨l₀ * σ + 5 * k, by nlinarith, fun η D D' ε hη hD hDD hε => ?_⟩
  have hD' : 0 < D' := hD.trans_le hDD
  -- the constants that depend on η, D' and ε
  obtain ⟨u, hu, hCu⟩ : ∃ u : ℝ, 1 ≤ u ∧ Cc * Real.exp (-u) ≤ ε / 2 := by
    refine ⟨max 1 (Real.log (Cc / (ε / 2))), le_max_left _ _, ?_⟩
    have h1 : Cc / (ε / 2) ≤ Real.exp (max 1 (Real.log (Cc / (ε / 2)))) := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; exact le_max_right _ _
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm]
    exact (div_le_iff₀ (by positivity)).1 h1
  set d₀ : ℝ := 1 / (16 * (β + σ)) with hd₀
  have hβσ : 0 < β + σ := by linarith
  have hd0 : 0 < d₀ := by positivity
  have hdσ : d₀ * (β + σ) = 1/16 := by rw [hd₀]; field_simp
  have hd1 : d₀ ≤ 1 := by nlinarith
  set M₁ : ℝ := D' + 6 * k * η / β with hM₁
  have hM₁0 : 0 ≤ M₁ := by positivity
  set M : ℝ := 2 * (M₁ + 60) + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  set T₀ := max t₀ s₀
  have hT₀ : 1 ≤ T₀ := ht₀.trans (le_max_left _ _)
  have g1 : 0 ≤ 1 / (d₀ * η) := by positivity
  have g2 : 0 ≤ 4/3 * rs / (d₀ * η) := by positivity
  have g3 : 0 ≤ T₀ / (l₀ * η) := by positivity
  have g4 : 0 ≤ 16 * β / η := by positivity
  have g5 : 0 ≤ 20 * K / η := by positivity
  obtain ⟨s₁, hs₁, age⟩ := first_age (C := Cc) (u := u) (M := M) (a₁ := l₀ * η) (d₁ := d₀ * η)
    (h₁ := η / 100) (ξ := ε / 18) hc0 hq (by linarith) hu hM0 (by positivity) (by positivity)
    (by positivity) (by positivity)
    (1 / (d₀ * η) + 4/3 * rs / (d₀ * η) + T₀ / (l₀ * η) + 16 * β / η + 20 * K / η) T₀ p
  refine ⟨max s₁ T₀, hs₁.trans (le_max_left _ _), ?_⟩
  intro S _ X s A hsA hA e z U W J he hUn _ _ _ _ hUJ _ hJ
  have hsT : T₀ ≤ s := (le_max_right _ _).trans hsA
  obtain ⟨-, scale⟩ := hs S X s ((le_max_right _ _).trans hsT)
  obtain ⟨low, up⟩ := scale A hA
  obtain ⟨-, a2, a3, a4, a5, a6⟩ := age s A ((le_max_left _ _).trans hsA) low up
  have s1 : 1 ≤ s := hT₀.trans hsT
  have s0 : 0 < s := by linarith
  have hA1 := hA.1
  have hA0 : 0 < A := by linarith
  have hAs : A ^ 2 ≤ s := (Real.le_sqrt hA0.le s0.le).1 up
  have hAA : A ≤ s := by nlinarith
  -- the height h, the long length and the short length
  obtain ⟨h, hh⟩ : ∃ h, h = η * A := ⟨_, rfl⟩
  have h0 : 0 < h := hh ▸ mul_pos hη hA0
  have hkh : h ≤ k * h := le_mul_of_one_le_left h0.le hk1
  have eL : l₀ * η * A = l₀ * h := by rw [hh]; ring
  have eD : d₀ * η * A = d₀ * h := by rw [hh]; ring
  have eE : η / 100 * A = h / 100 := by rw [hh]; ring
  rw [eL] at a3 a5
  rw [eD] at a4 a6
  rw [eE] at a5
  have b1 : 1 ≤ d₀ * h := by
    rw [← eD, ← div_le_iff₀' (by positivity)]; linarith
  have b2 : 4/3 * rs ≤ d₀ * h := by
    rw [← eD, ← div_le_iff₀' (by positivity)]; linarith
  have b3 : T₀ ≤ l₀ * h := by
    rw [← eL, ← div_le_iff₀' (by positivity)]; linarith
  have b4 : 16 * β ≤ h := by
    rw [hh, ← div_le_iff₀' hη]; linarith
  have b5 : 20 * K ≤ h := by
    rw [hh, ← div_le_iff₀' hη]; linarith
  rw [← hh]
  -- the scale function and the cost bounds
  obtain ⟨⟨w, hw⟩, hcost⟩ := hc S X
  have hws : w s = A :=
    (hs S X s ((le_max_right _ _).trans hsT)).1.unique (hw s ((le_max_left _ _).trans hsT)) hA
  obtain ⟨hbd, ⟨lam, hlam⟩, hcost⟩ := hcost w hw
  obtain ⟨G, -, hG⟩ := hcost lam hlam e s u z he s1 hu
  obtain ⟨hG₁, hG₂⟩ := hG
  have hfail := (costs_fail X hG₁ hG₂).trans hCu
  have hwrs : IsScale X rs (w rs) := hw rs (hr₀.trans (le_max_left _ _))
  obtain ⟨q1, q2, hdual⟩ := charge S X (w rs) lam hwrs
  obtain ⟨hdual, hP⟩ := hdual hbd hlam
  set qs := w rs ^ 2 / rs
  have q0 : 0 < qs := (one_div_pos.2 hrs0).trans_le q1
  -- the times
  lift e to Time using he
  obtain ⟨s', rfl⟩ : ∃ s' : Time, (s':ℝ) = s := ⟨⟨s, s0.le⟩, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Time, (L:ℝ) = l₀ * h := ⟨⟨l₀ * h, by positivity⟩, rfl⟩
  obtain ⟨Ds, hDs⟩ : ∃ Ds : Time, (Ds:ℝ) = d₀ * h := ⟨⟨d₀ * h, by positivity⟩, rfl⟩
  have eB : (((e + s' : Time) : ℝ)) = e + s' := NNReal.coe_add _ _
  have eBA : ((e + s' : Time) : ℝ) - e = s' := by rw [eB]; ring
  -- the sites
  let V : Finset ℤ := (near_finite z ((M₁ + 30) * s')).toFinset
  let Y : Finset ℤ := (near_finite z ((M₁ + 60) * s')).toFinset
  have mV : ∀ x : ℤ, x ∈ V ↔ |(x:ℝ) - z| ≤ (M₁ + 30) * s' := fun x => (near_finite _ _).mem_toFinset
  have mY : ∀ x : ℤ, x ∈ Y ↔ |(x:ℝ) - z| ≤ (M₁ + 60) * s' := fun x => (near_finite _ _).mem_toFinset
  have hYc : (Y.card : ℝ) ≤ M * s' := by
    refine (near_card z (by positivity)).trans ?_
    rw [hM]; linarith
  have hUf : U.Finite := (near_finite z _).subset (hUJ.trans hJ)
  have hJs : ∀ x ∈ J, |(x:ℝ) - z| ≤ D' * s' := fun x hx =>
    (hJ hx).trans (mul_le_mul_of_nonneg_left hAs hD'.le)
  have hI : ∀ x : ℤ, toll β U x ≤ 5 * (k * h) + h / 2 → x ∈ sitesNear z (M₁ * s') := by
    intro x hx
    obtain ⟨x', hx', hd'⟩ := toll_near (β := β) hUn hUf x
    have h1 : |(x':ℝ) - x| ≤ 6 * k * η / β * s' := by
      have h2 : |(x':ℝ) - x| ≤ 6 * (k * h) / β := by
        rw [le_div_iff₀ hβ]; linarith
      refine h2.trans ?_
      rw [hh, show 6 * (k * (η * A)) / β = 6 * k * η / β * A by ring]
      exact mul_le_mul_of_nonneg_left hAA (by positivity)
    have h2 := hJs x' (hUJ hx')
    have h3 := abs_sub_le (x:ℝ) x' z
    rw [abs_sub_comm (x:ℝ) x'] at h3
    change |(x:ℝ) - z| ≤ M₁ * s'
    rw [hM₁, add_mul]
    linarith
  have hsp := (sticky_speed X).2.2.2
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := heights_fit hk1 h0 hrs1 hβ
    (show X.speed 0 + 50 ≤ σ by linarith) q1 q2 hεk hε0 hε4.le hdσ hd0 b2 b4 b5
  have key := power_sticky X (W := w) (t₀ := t₀) (qs := qs) (lam := lam) (ε := ε₀) (C := Cc)
    (b := u) (z := z) (ε₁ := ε / 2) (R₁ := (M₁ + 30) * s') (Λ := logSize u M s')
    (E₁ := Real.sqrt (l₀ * h)) (er := h / 100) (K := K) (β := β) (H := 5 * (k * h)) (g := h / 2)
    (h := h) (k := p) (m := k) (A₀ := e) (B₀ := e + s') (D := Ds) (L := L) (Y := Y) (V := V)
    (U := U) (J := J) (T := W) (I₁ := sitesNear z (M₁ * s')) (c := toll β U)
    (NNReal.coe_le_coe.1 (by rw [hDs]; exact b1))
    (NNReal.coe_le_coe.1 (by
      rw [hDs, hL]; exact mul_le_mul_of_nonneg_right (hd1.trans hl1) h0.le))
    (add_le_add_right (NNReal.coe_le_coe.1 (by rw [hL]; exact a3)) e)
    (by rw [eBA]; exact hfail)
    (fun x hx y hy => by
      rw [eBA] at hy
      have h1 : |(x:ℝ) - z| ≤ M₁ * s' := hx
      have := abs_sub_le (y:ℝ) x z
      rw [mV]; linarith)
    (fun x hx y hy => by
      rw [eBA] at hy
      rw [mV] at hx
      have := abs_sub_le (y:ℝ) x z
      rw [mY]; linarith)
    (fun x hx => (mV x).1 hx) hu (by linarith)
    (by
      rw [eBA, max_eq_left ((le_max_left _ _).trans hsT), hws]
      exact window_logs s1 hA1 hM₁0)
    hdual
    (fun x hx hxL => by
      rw [hL] at hxL
      have h1 : t₀ ≤ max x t₀ := le_max_right _ _
      have h2 : max x t₀ ≤ l₀ * h := max_le hxL ((le_max_left _ _).trans b3)
      have h3 := scale_mono (by linarith) h2 (hw _ h1) (hw _ (h1.trans h2))
      exact ⟨by linarith [(hw _ h1).1],
        h3.trans ((hs S X _ ((le_max_right _ _).trans b3)).2 _ (hw _ (h1.trans h2))).2⟩)
    (by rw [hDs]; exact a4) a5 hP hK.le q0.le hβ (by positivity) hε0.le hε4.le
    (toll_lip hβ.le) (toll_nonneg hβ.le) (fun x hx => toll_zero hx) hI
    (fun x _ => toll_near hUn hUf x)
    (fun x hx => Finset.mem_coe.2 ((mV x).2 ((hJs x hx).trans
      (mul_le_mul_of_nonneg_right (by
        have : 0 ≤ 6 * k * η / β := by positivity
        linarith) s0.le))))
    hUJ (by rw [hL]; exact n1) (by rw [hDs]; exact n2) (by rw [hL]; exact n3) n4
    (by rw [hDs]; exact n5)
    h0.le (by positivity) (by linarith [mul_pos hk0 h0]) (by linarith)
  rw [eB, hDs, hL] at key
  have := X.prob
  refine (measureReal_mono (compl_subset_compl.2 (joined_raise X n6))).trans (key.trans ?_)
  have h1 := mul_le_mul_of_nonneg_right hYc (Real.exp_pos (-3 * (d₀ * h))).le
  linarith

end TetrominoDeposition.Mix.Repeated
