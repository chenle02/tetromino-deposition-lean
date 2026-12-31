/-
Le Chen. Relative duration and width cutoffs for two distant columns. Book L:rc-apart, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.Apart.Target
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Filter

namespace TetrominoDeposition.Ring.Separation

private lemma distance {A b D K c₀ : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hD : 1 ≤ D) (hc₀ : 0 < c₀) (h : max (8*D) (24*K/c₀) ≤ A/b) :
    let d := A^2/8/b^2
    D ≤ d ∧ 3*K*A ≤ c₀*d*b := by
  intro d
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  have hx : 1 ≤ A/b := by linarith only [h₁,hD]
  have he : d = (A/b)^2/8 := by
    unfold d
    rw [div_right_comm,div_pow]
  constructor
  · rw [he,le_div_iff₀ (by norm_num),mul_comm D,sq]
    exact h₁.trans (le_mul_of_one_le_right (zero_le_one.trans hx) hx)
  · have eq : 8*d*b = A/b*A := by
      rw [he,mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0),sq,mul_assoc,div_mul_cancel₀ _ hb.ne']
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc₀).mp h₂) hA.le
    rw [mul_right_comm _ c₀,← eq] at hh
    linarith only [hh]

/-- Choose the relative cutoff before the match, the shortfall test
and the width. The upper ratio only needs the square-root estimate. -/
lemma scales {a R c₀ c₁ C d₀ K : ℝ} (ha : 0 < a) (hR : 1 ≤ R)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hC : 0 < C) (hd₀ : 1 ≤ d₀) (hK : 1 ≤ K) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ℓ₀ ≤ 1 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ →
      ∀ {B : ℝ → ℝ} {t₀ T r : ℝ}, Box.firstRatios B t₀ a R →
      t₀ ≤ T → t₀ ≤ r → ℓ/2 ≤ r/T → r/T ≤ ℓ →
      let b := B r
      let A := B T
      let d := A^2/8/b^2
      d₀ ≤ d ∧ C * Real.exp (-(c₁*d)) ≤ 1/10 ∧ 3*K*A ≤ c₀*d*b ∧
        3*K*A ≤ (3*K*Real.sqrt (2/ℓ))*b ∧ b^2 ≤ A^2 := by
  let D := d₀ + 10*C/c₁
  have hd : d₀ ≤ D := le_add_of_nonneg_right (by positivity)
  let H := max (8*D) (24*K/c₀)
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop ha).eventually (eventually_ge_atTop (H*R)))
  have hn : 1 ≤ max 1 m := le_max_left _ _
  have hn' := zero_lt_one.trans_le hn
  have hone := div_le_self zero_le_one hn
  refine ⟨1 / max 1 m,by positivity,hone,?_⟩
  intro ℓ hℓ hsmall B t₀ T r hr ht hs hlo hhi b A d
  have ht' := zero_lt_one.trans_le (hr.1.trans ht)
  have hs' := zero_lt_one.trans_le (hr.1.trans hs)
  have hb : 0 < b := hr.2.2.2.1 _ hs
  have hA : 0 < A := hr.2.2.2.1 _ ht
  have hrt := (div_le_one ht').mp (hhi.trans (hsmall.trans hone))
  have hlow : m ≤ T/r := by
    refine (le_max_right 1 m).trans ((le_div_iff₀ hs').mpr ?_)
    simpa only [one_mul,mul_comm r] using (div_le_div_iff₀ ht' hn').mp (hhi.trans hsmall)
  have hu : T/r ≤ 2/ℓ := by
    apply (div_le_div_iff₀ hs' hℓ).mpr
    linarith only [(div_le_div_iff₀ (by norm_num : (0:ℝ) < 2) ht').mp hlo]
  obtain ⟨hlo',hhi'⟩ := hr.2.2.2.2.2 _ _ hs hrt
  have hg : H ≤ A/b := ((le_div_iff₀ (zero_lt_one.trans_le hR)).mpr (hm _ hlow)).trans hlo'
  obtain ⟨hD,hcost⟩ := distance hA hb (hd₀.trans hd) hc₀ hg
  refine ⟨hd.trans hD,?_,hcost,?_,pow_le_pow_left₀ hb.le (hr.2.2.2.2.1 hs ht hrt) 2⟩
  · have hrate : 10*C/c₁ ≤ d := (le_add_of_nonneg_left (zero_le_one.trans hd₀)).trans hD
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith only [(div_le_iff₀ hc₁).mp hrate, Real.add_one_le_exp (c₁*d)]
  · rw [mul_assoc (3*K)]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hb).mp (hhi'.trans (Real.sqrt_le_sqrt hu))) (by positivity)

/-- Once the shortfall cutoff S is fixed, every allowed duration reaches
it at all matches above a single width cutoff. -/
lemma cutoff {B : ℝ → ℝ} {t₀ a R ℓ S : ℝ} (hr : Box.firstRatios B t₀ a R)
    (hℓ : 0 < ℓ) (hS : t₀ ≤ S) :
    ∃ L₀ : ℕ, 6 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L:ℝ) →
      ∀ r : ℝ, ℓ/2 ≤ r/T → S ≤ r := by
  let U := max S (2*S/ℓ)
  obtain ⟨m,hm⟩ := exists_nat_gt ((B U)^2)
  refine ⟨max 6 m,le_max_left _ _,?_⟩
  intro L hL T ht he r hlo
  have hT : U < T := by
    by_contra! h
    have hu : t₀ ≤ U := hS.trans (le_max_left _ _)
    have hh := pow_le_pow_left₀ (hr.2.2.2.1 T ht).le (hr.2.2.2.2.1 ht hu h) 2
    exact hm.not_ge (((Nat.cast_le.mpr (max_le_iff.mp hL).2).trans_eq he.symm).trans hh)
  have h₁ := (div_le_iff₀ hℓ).mp ((le_max_right S _).trans hT.le)
  have h₂ := (le_div_iff₀ (zero_lt_one.trans_le (hr.1.trans ht))).mp hlo
  linarith only [h₁,h₂]

end TetrominoDeposition.Ring.Separation
