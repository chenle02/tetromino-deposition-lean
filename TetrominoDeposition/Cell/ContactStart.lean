/-
Le Chen. Both colours at the cut continue from one site. Book, Chapter 15. After the wait for
an E launch each colour has a prefix to the last left site k. With the best continuation from
there it loses at most a multiple of h.
-/
module

public import TetrominoDeposition.Cell.ContactWait
public import TetrominoDeposition.Cell.PairedContactsEndPrices
public import TetrominoDeposition.Cell.SlabTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell.ContactStart

open Graphical IncrementSupply Competition

variable {n : Counts} {B : Bits} {s s₁ w t : Time} {y a : ℤ} {h E : ℝ}

/-- The colours on the two sides of the cut. -/
lemma cut_colours (hn : good n) (hst : s ≤ t) (hy : 1 ≤ y) :
    right n (marks B) t s y (cut n (marks B) t s y a) + ((a:ℝ) : WithBot ℝ) ≤
        left n (marks B) t s (cut n (marks B) t s y a) ∧
      left n (marks B) t s (cut n (marks B) t s y a + 1) ≤
        right n (marks B) t s y (cut n (marks B) t s y a + 1) + ((a:ℝ) : WithBot ℝ) := by
  have hk := left_half_line hn hst B y hy a
  constructor
  · rcases hk.1 with ⟨v, hv, he⟩ | ⟨-, he, hf⟩
    · exact he.trans_eq hv.symm
    · change left n (marks B) t s (cut n (marks B) t s y a) = ⊥ at he
      change right n (marks B) t s y (cut n (marks B) t s y a) = ⊥ at hf
      rw [he, hf, WithBot.bot_add]
  · by_contra! hu
    obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hu)
    have hg : cut n (marks B) t s y a + 1 ≤ cut n (marks B) t s y a :=
      hk.2 (Or.inl ⟨v, hv.symm, hu.le.trans_eq hv.symm⟩)
    omega

lemma lift_mono : Monotone lift := by
  intro u v huv
  cases u with
  | bot => exact bot_le
  | coe p =>
    cases v with
    | bot => exact absurd huv (not_le.mpr (WithBot.bot_lt_coe p))
    | coe q =>
      change ((p:ℝ) : WithBot ℝ) ≤ ((q:ℝ) : WithBot ℝ)
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast WithBot.coe_le_coe.mp huv)

lemma earlier (hn : good n) (h₁ : s₁ ≤ s) (hst : s ≤ t) (i z : ℤ) :
    passage n (marks B) s t i z ≤ passage n (marks B) s₁ t i z :=
  (le_add_of_nonneg_left (passage_stay hn h₁)).trans (join_bound hn h₁ hst)

/-- Both colours reach k = cut at the time s₁ after the wait, with the loss E
of the remaining score. -/
lemma shared_start (hn : good n) (hst : s ≤ t) (hy : 1 ≤ y) (h₁ : s₁ ≤ s - w)
    (hC : Contact n (marks B) t s y a h)
    (hx : fieldOf n B ∉ ContactWait.silentAt s w (cut n (marks B) t s y a))
    (e₀ : rest n (marks B) s (cut n (marks B) t s y a) ≤
      rest n (marks B) s₁ (cut n (marks B) t s y a) + E)
    (e₁ : rest n (marks B) s (cut n (marks B) t s y a + 1) ≤
      rest n (marks B) s₁ (cut n (marks B) t s y a) + E) :
    let k := cut n (marks B) t s y a
    ((best n (marks B) t y a - (h + E) : ℝ) : WithBot ℝ) ≤
        left n (marks B) t s₁ k + ((rest n (marks B) s₁ k : ℝ) : WithBot ℝ) ∧
      ((best n (marks B) t y a - (h + E) : ℝ) : WithBot ℝ) ≤
        right n (marks B) t s₁ y k + ((a:ℝ) : WithBot ℝ) +
          ((rest n (marks B) s₁ k : ℝ) : WithBot ℝ) := by
  intro k
  obtain ⟨hl,hr⟩ := cut_colours (B := B) (a := a) hn hst hy
  have hsw : s₁ ≤ s := h₁.trans tsub_le_self
  -- one step of arithmetic: a total at s passes to s₁
  have step : ∀ (U V : WithBot ℝ) (p : ℝ), U ≤ V → p ≤ rest n (marks B) s₁ k + E →
      ((best n (marks B) t y a - h : ℝ) : WithBot ℝ) ≤ U + (p : WithBot ℝ) →
      ((best n (marks B) t y a - (h + E) : ℝ) : WithBot ℝ) ≤
        V + ((rest n (marks B) s₁ k : ℝ) : WithBot ℝ) := by
    intro U V p hUV hp hle
    have h2 := hle.trans (add_le_add hUV (WithBot.coe_le_coe.mpr hp))
    cases V with
    | bot => exact absurd h2 (by rw [WithBot.bot_add]; exact not_le.mpr (WithBot.bot_lt_coe _))
    | coe v =>
      rw [← WithBot.coe_add, WithBot.coe_le_coe] at h2 ⊢
      linarith
  have hL := hC.1
  have hR := hC.2
  rw [total, joint, max_eq_left hl] at hL
  rw [total, joint, max_eq_right hr] at hR
  refine ⟨step _ _ _ (lift_mono (earlier hn hsw hst k 0)) e₀ hL,
    step _ _ _ (add_le_add_left (lift_mono ?_) _) e₁ hR⟩
  exact (ContactWait.wait_prefix hn hx hst y).trans
    (earlier hn h₁ (tsub_le_self.trans hst) k y)

/-- The loss in the regular region: at most (9C+3)h. -/
lemma smooth_start (hn : good n) (hst : s ≤ t) (hy : 1 ≤ y) (hh : 1 ≤ h) {C ρ : ℝ} {R : Time}
    (hC0 : 0 ≤ C) (hρ : 1 ≤ ρ) (hw : s₁ ≤ s - w) (hR : s - R ≤ s₁)
    (hs : (s:ℝ) ≤ s₁ + (3*h + 5)) (hC : Contact n (marks B) t s y a h)
    (hx : fieldOf n B ∉ ContactWait.silentAt s w (cut n (marks B) t s y a))
    (hS : Slab.Smooth n B s R (cut n (marks B) t s y a) ρ h C) :
    let k := cut n (marks B) t s y a
    ((best n (marks B) t y a - (9*C+3)*h : ℝ) : WithBot ℝ) ≤
        left n (marks B) t s₁ k + ((rest n (marks B) s₁ k : ℝ) : WithBot ℝ) ∧
      ((best n (marks B) t y a - (9*C+3)*h : ℝ) : WithBot ℝ) ≤
        right n (marks B) t s₁ y k + ((a:ℝ) : WithBot ℝ) +
          ((rest n (marks B) s₁ k : ℝ) : WithBot ℝ) := by
  intro k
  have hsw : s₁ ≤ s := hw.trans tsub_le_self
  have k0 : |(k:ℝ) - (cut n (marks B) t s y a : ℤ)| ≤ ρ := by
    simpa [k] using zero_le_one.trans hρ
  have k1 : |((k+1 : ℤ):ℝ) - (cut n (marks B) t s y a : ℤ)| ≤ ρ := by simpa [k] using hρ
  have ht := ((hS.2 s₁ s hR hsw le_rfl).1 k k0).2
  have hx1 := hS.1 s tsub_le_self le_rfl (k+1) k k1 k0
  have hd : |((k+1 : ℤ):ℝ) - k| = 1 := by simp
  rw [hd] at hx1
  have hb : C * ((s:ℝ) - s₁ + h) ≤ 9*C*h := by
    have : (s:ℝ) - s₁ + h ≤ 9*h := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hC0]
  have key := shared_start (E := 9*C*h + 2*h) hn hst hy hw hC hx
    (by change rest n (marks B) s k ≤ rest n (marks B) s₁ k + _; linarith)
    (by change rest n (marks B) s (k+1) ≤ rest n (marks B) s₁ k + _
        linarith [(abs_le.mp hx1).2])
  have he : h + (9*C*h + 2*h) = (9*C+3)*h := by ring
  rw [he] at key
  exact key

end TetrominoDeposition.Cell.ContactStart
