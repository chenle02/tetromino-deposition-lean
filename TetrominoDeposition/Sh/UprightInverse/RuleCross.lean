/-
Le Chen. I9, L:sh-i9, Chapter 20. Adapted from Sh/InverseScale/RuleCross.lean for the bar
with move reward 3/4.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Rule
public import TetrominoDeposition.Sh.UprightInverse.RuleGap
public import TetrominoDeposition.Sh.UprightScales.TiltOrder
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Inverse

open Graphical Cell

variable {n : Counts} {t : Time} {x y Y Z : ℤ} {f A R D G l u : ℝ} {m : ℕ}

/-- The best score of a path to y from the line of slope u. -/
def tiltAt (n : Counts) (t : Time) (u : ℝ) (y : ℤ) : ℝ := run (3/4) n full 0 (fun x => u * x) t y

/-- The change of the tilted excess from output 0 to output y. -/
def drift (n : Counts) (t : Time) (u : ℝ) (y : ℤ) : ℝ :=
  (tiltAt n t u y - flat n t y) - (tilt n t u - flat n t 0)

lemma route_of_best (hn : good n) (h : best (3/4) n full 0 t x y = ↑f) :
    ∃ (cs : List ℤ) (q : ℤ), Route n (marks full) 0 y (Ioc 0 t) cs x q ∧ reward (3/4) cs = f := by
  obtain ⟨cs, ⟨q, hr⟩, e⟩ := ((best_coe hn bot_le).mp h).1
  exact ⟨cs, q, hr, by rw [e]⟩

lemma link_of_best (hn : good n) (h : best (3/4) n full 0 t x 0 = ↑f) :
    ∃ cs, link t n cs ∧ cs.sum = x ∧ reward (3/4) cs = f := by
  obtain ⟨cs, q, hr, e⟩ := route_of_best hn h
  have hx := ((wordLaw (3/4) (by constructor <;> norm_num)).2 _ _ _ _ _ _ _ _ ⟨⟨q, hr⟩, rfl⟩).1
  rw [zero_add] at hx
  exact ⟨cs, (link_self hn.1).mpr ⟨q, hx ▸ hr⟩, hx.symm, e⟩

/-- A flat winner with its value, close to its output if no flat winner strays. -/
lemma flat_best (hn : good n) (t : Time) (y : ℤ) (no : ¬stray n t y R) :
    ∃ x : ℤ, best (3/4) n full 0 t x y = ↑(flat n t y) ∧ |(x : ℝ) - y| ≤ R := by
  obtain ⟨x, a, h, e⟩ := (UprightScales.run_best (3/4) full hn (bot_le : (0 : Time) ≤ t) 0 y).2
  rw [Pi.zero_apply, zero_add] at e
  have e : flat n t y = a := e
  refine ⟨x, e ▸ h, not_lt.mp fun hx => no ?_⟩
  obtain ⟨cs, q, hr, hc⟩ := route_of_best hn h
  exact ⟨x, cs, q, hr, hc.trans e.symm, hx⟩

/-- The one-sided step, for the direction σ. -/
lemma far_word (hn : good n) (hl : 0 < l) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hY : best (3/4) n full 0 t Y 0 = ↑f) (win : tilt n t (σ * l) = σ * l * Y + f)
    (hZ : best (3/4) n full 0 t Z 0 = ↑(flat n t 0)) (hZR : |(Z : ℝ)| ≤ R)
    (hG : G / 2 < σ * l * (Y - Z)) (no : ¬stray n t (σ * m) R)
    (hD : drift n t (σ * l) (σ * m) ≤ D) :
    ∃ cs, link t n cs ∧ flat n t 0 ≤ reward (3/4) cs + max (l * (m + 2 * R)) D ∧
      min (G / (2 * l)) (m - 2 * R) ≤ |(cs.sum : ℝ) - Z| := by
  obtain ⟨Z', hZ', hR'⟩ := flat_best hn t (σ * m) no
  have hst : (0 : Time) ≤ t := bot_le
  push_cast at hR'
  have b₁ := abs_le.mp hZR
  have b₂ := abs_le.mp hR'
  by_cases far : σ * Z' ≤ σ * Y
  · obtain ⟨c, hc, hloss⟩ := UprightScales.crossing_loss (ρ := (3/4)) (b := full) (i := 0) (j := σ * m)
      (F := fun x => σ * l * x) hn hst (by
        rcases hσ with rfl | rfl
        · exact .inl ⟨by omega, by omega⟩
        · exact .inr ⟨by omega, by omega⟩) hY hZ' win rfl
    obtain ⟨cs, h, hs, e⟩ := link_of_best hn hc
    refine ⟨cs, h, ?_, (min_le_right _ _).trans ?_⟩
    · have h₁ : flat n t 0 - c ≤ drift n t (σ * l) (σ * m) := hloss
      rw [e]
      linarith [le_max_right (l * (m + 2 * R)) D]
    · rw [hs]
      rcases hσ with rfl | rfl
      · push_cast at b₂
        exact le_trans (by linarith) (le_abs_self _)
      · push_cast at b₂
        exact le_trans (by linarith) (neg_le_abs _)
  · obtain ⟨cs, h, hs, e⟩ := link_of_best hn hY
    have hw := (UprightScales.winner_loss (ρ := (3/4)) (b := full) (F := fun x => σ * l * x) hn hst hY hZ
      win rfl).2
    have near : (σ : ℝ) * Y ≤ σ * Z' := by exact_mod_cast (not_le.mp far).le
    refine ⟨cs, h, ?_, (min_le_left _ _).trans ?_⟩
    · have : (σ : ℝ) * (Y - Z) ≤ m + 2 * R := by
        rcases hσ with rfl | rfl <;> push_cast at near b₂ ⊢ <;> linarith
      have h₂ := mul_le_mul_of_nonneg_left this hl.le
      rw [e]
      linarith [le_max_left (l * (m + 2 * R)) D]
    · rw [hs, div_le_iff₀ (by positivity)]
      have h₃ : (σ : ℝ) * (Y - Z) ≤ |(Y : ℝ) - Z| := by
        rcases hσ with rfl | rfl
        · simpa using le_abs_self ((Y : ℝ) - Z)
        · simpa using neg_le_abs ((Y : ℝ) - Z)
      have h₄ := mul_le_mul_of_nonneg_left h₃ hl.le
      linarith

/-- Two words of small loss with distant inputs. -/
theorem apart (hn : good n) (hl : 0 < l) (hG : G < spread n t l) (h0 : ¬stray n t 0 R)
    (h₁ : ¬stray n t m R) (h₂ : ¬stray n t (-m) R) (hD : drift n t l m ≤ D)
    (hD' : drift n t (-l) (-m) ≤ D) (hA : max (l * (m + 2 * R)) D ≤ A) (hA0 : 0 ≤ A) :
    ∃ cs ds, near A (link t n) cs ∧ near A (link t n) ds ∧
      min (G / (2 * l)) (m - 2 * R) ≤ |(cs.sum : ℝ) - ds.sum| := by
  have hst : (0 : Time) ≤ t := bot_le
  obtain ⟨Z, hZ, hR⟩ := flat_best hn t 0 h0
  rw [Int.cast_zero, sub_zero] at hR
  obtain ⟨ds, hd, hdz, hde⟩ := link_of_best hn hZ
  have hdn : near A (link t n) ds := (near_iff hn).mpr ⟨hd, by linarith⟩
  have winner (u : ℝ) : ∃ (Y : ℤ) (f : ℝ), best (3/4) n full 0 t Y 0 = ↑f ∧ tilt n t u = u * Y + f ∧
      f ≤ flat n t 0 := by
    obtain ⟨Y, f, h, e⟩ := (UprightScales.run_best (3/4) full hn hst (fun x => u * x) 0).2
    refine ⟨Y, f, h, e, ?_⟩
    have := (UprightScales.run_best (3/4) full hn hst 0 0).1 Y f h
    rwa [Pi.zero_apply, zero_add] at this
  obtain ⟨Y, f, hY, e, hf⟩ := winner l
  obtain ⟨Y', f', hY', e', hf'⟩ := winner (-l)
  have key : ∃ cs, link t n cs ∧ flat n t 0 ≤ reward (3/4) cs + max (l * (m + 2 * R)) D ∧
      min (G / (2 * l)) (m - 2 * R) ≤ |(cs.sum : ℝ) - Z| := by
    unfold spread at hG
    rcases lt_or_ge (G / 2) (l * (Y - Z)) with h | h
    · exact far_word (σ := 1) hn hl (.inl rfl) hY (by simpa using e) hZ hR (by simpa using h)
        (by simpa using h₁) (by simpa using hD)
    · exact far_word (σ := -1) hn hl (.inr rfl) hY' (by simpa using e') hZ hR
        (by push_cast; linarith) (by simpa using h₂) (by simpa using hD')
  obtain ⟨cs, hc, hloss, hx⟩ := key
  exact ⟨cs, ds, (near_iff hn).mpr ⟨hc, by linarith⟩, hdn, hdz ▸ hx⟩

/-- The two choices of the rule are at least as far apart as any two admissible words. -/
lemma pick_gap (hn : good n) (hA : 0 ≤ A) {cs ds : List ℤ} (hc : near A (link t n) cs)
    (hd : near A (link t n) ds) :
    |(cs.sum : ℝ) - ds.sum| ≤ (pick A t true n).sum - (pick A t false n).sum := by
  have h₁ := (pick_spec hn hA t true).2
  have h₂ := (pick_spec hn hA t false).2
  simp only [Bool.false_eq_true, ite_false, ite_true] at h₁ h₂
  have a₁ : (cs.sum : ℝ) ≤ (pick A t true n).sum := by exact_mod_cast h₁ cs hc
  have a₂ : (ds.sum : ℝ) ≤ (pick A t true n).sum := by exact_mod_cast h₁ ds hd
  have a₃ : ((pick A t false n).sum : ℝ) ≤ cs.sum := by exact_mod_cast h₂ cs hc
  have a₄ : ((pick A t false n).sum : ℝ) ≤ ds.sum := by exact_mod_cast h₂ ds hd
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma drift_right (hn : good n) (hl : 0 ≤ l) (t : Time) (m : ℕ) : 0 ≤ drift n t l m := by
  have h := UprightScales.run_difference (3/4) full hn (bot_le : (0 : Time) ≤ t)
    (F := fun x => l * x) (G := 0) (by
      intro i j hij
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      simpa using mul_le_mul_of_nonneg_left this hl) (show (0 : ℤ) ≤ m by omega)
  exact sub_nonneg.mpr h

lemma drift_left (hn : good n) (hl : 0 ≤ l) (t : Time) (m : ℕ) : 0 ≤ drift n t (-l) (-m) := by
  have h := UprightScales.run_difference (3/4) full hn (bot_le : (0 : Time) ≤ t)
    (F := 0) (G := fun x => -l * x) (by
      intro i j hij
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      simpa using mul_le_mul_of_nonneg_left this hl) (show -(m : ℤ) ≤ 0 by omega)
  have h : flat n t (-m) - tiltAt n t (-l) (-m) ≤ flat n t 0 - tilt n t (-l) := h
  unfold drift
  linarith

end TetrominoDeposition.Sh.Upright.Inverse
