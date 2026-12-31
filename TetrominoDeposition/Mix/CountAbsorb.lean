/-
Le Chen. The moments of the number of near winners of one source from
their recursion in the allowance. The induction is the one for a fixed fraction, at the
allowance h/sqrt(alpha), and all constants come before the diagram. Book, Chapter 19,
L:mix-count, E:mix-28.
-/
module

public import TetrominoDeposition.Mix.SiteCountTarget
public import TetrominoDeposition.Mix.MedianModel
public import TetrominoDeposition.Cell.FixedCountClosure

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Ages Graphical Cell

/-- The recursion of the moments in the allowance. All constants come before the diagram. -/
def CountRecursion.{v} : Prop :=
  ∃ lam om P₀ : ℝ, 0 < lam ∧ lam < 1 ∧ om < lam/2 ∧ 1 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P → ∀ j : ℕ,
    ∃ A B D c H : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ D ∧ 0 < c ∧ 1 ≤ H ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T r : ℝ), X.α ≤ T → 0 ≤ r → r ≤ T →
        ∀ (y : ℤ) (h : ℝ), H ≤ h → r ≤ 3 * h^P →
          winnerMoment X T r y (j+1) h ≤
            ENNReal.ofReal (A * Real.exp (A * h^(1-lam))) * (1 + winnerMoment X T r y j (B*h)) +
              FixedCount.tail (winnerMoment X T r y (j+1)) A D c (1-om) h

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

lemma physical_up {r T : ℝ} (h : r ≤ T) : X.physical r ≤ X.physical T :=
  Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right h X.pos.le)

lemma winner_mono {r T : ℝ} (h : r ≤ T) (y : ℤ) (j : ℕ) : Monotone (winnerMoment X T r y j) :=
  fun _ _ hab => FixedCount.moment_mono X.clocks (physical_up X h) y j
    (div_le_div_of_nonneg_right hab (unit_pos X).le)

lemma winner_cap {r T : ℝ} (h : r ≤ T) (y : ℤ) (j : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ x, winnerMoment X T r y j x ≤ K := by
  obtain ⟨K,hK,h1⟩ := FixedCount.moment_cap X.clocks (physical_up X h) y j
  exact ⟨K,hK,fun x => h1 _⟩

/-- **The moments from their recursion.** -/
theorem winner_of_recursion (h : CountRecursion.{v}) : UniformWinnerCount.{v} := by
  obtain ⟨lam,om,P₀,hl,h1,ho,hp,recu⟩ := h
  refine ⟨lam/2,P₀,by linarith,by linarith,hp,fun P hP => ?_⟩
  let γ := 1 - lam/2
  have hg : 0 < γ := by unfold γ; linarith
  have hP0 : 0 ≤ P := by linarith
  have orders : ∀ j : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S)
      (T r : ℝ), X.α ≤ T → 0 ≤ r → r ≤ T → ∀ (y : ℤ) (h : ℝ), 1 ≤ h → r ≤ 3 * h^P →
        winnerMoment X T r y j h ≤ ENNReal.ofReal (C * Real.exp (C * h^γ)) := by
    intro j
    induction j with
    | zero =>
      refine ⟨1,le_rfl,fun S _ X T r _ _ _ y x hx _ => ?_⟩
      have he : 1 ≤ Real.exp (x^γ) := Real.one_le_exp_iff.mpr (by positivity)
      simpa [winnerMoment, FixedCount.moment] using ENNReal.ofReal_le_ofReal he
    | succ j ih =>
      obtain ⟨C,hC,ih⟩ := ih
      obtain ⟨A,B,D,c,H,ha,hb,hd,hc,hh,step⟩ := recu P hP j
      obtain ⟨L,hL,good⟩ := FixedCount.good_cost ha hb hC hg
        (show 1-lam ≤ γ by unfold γ; linarith)
      obtain ⟨U,hU,hu⟩ := FixedCount.absorb (by linarith : 0 < A) (by linarith : 0 < D) hc hg
        (show γ < 1-om by unfold γ; linarith) hL hh
      refine ⟨U,hU,fun S _ X T r hT hr hrT y => ?_⟩
      let ok := fun x : ℝ => r ≤ 3 * x^P
      have up : ∀ {x z : ℝ}, 1 ≤ x → x ≤ z → ok x → ok z :=
        fun hx hxz ho => le_trans ho (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (zero_le_one.trans hx) hxz hP0) (by norm_num))
      refine hu _ ok (winner_mono X hrT y (j+1)) up (winner_cap X hrT y (j+1)) ?_
      intro x hx hok
      have hx1 := hh.trans hx
      have bx := le_mul_of_one_le_left (zero_le_one.trans hx1) hb
      refine (step S X T r hT hr hrT y x hx hok).trans (add_le_add (le_trans ?_
        (good x _ hx1 (ih S X T r hT hr hrT y _ (hx1.trans bx) (up hx1 bx hok)))) le_rfl)
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact le_mul_of_one_le_right (by linarith)
        (Real.one_le_rpow (by linarith) (by linarith))
  choose C _ hC using orders
  exact ⟨C,fun j _ S _ X T r hT hr hrT y x hx ho => hC j S X T r hT hr hrT y x hx ho⟩

end TetrominoDeposition.Mix
