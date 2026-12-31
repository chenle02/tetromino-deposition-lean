/-
Le Chen. Approximate a product on a cube, retaining the orthant test. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.DoubleMomentsDifferences

@[expose] public section
noncomputable section

open MeasureTheory Filter Finset

namespace TetrominoDeposition.Endgame.Three

def poly (s : List (Fin 3)) (x : Point) : ℝ := (s.map x).prod

lemma poly_bound {L : ℝ} (s : List (Fin 3)) {x : Point} (hx : ∀ i, |x i| ≤ L) :
    |poly s x| ≤ L ^ s.length := by
  induction s with
  | nil => simp [poly]
  | cons i s ih =>
    rw [show poly (i :: s) x = x i * poly s x by simp [poly],
      abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul (hx i) ih (abs_nonneg _) ((abs_nonneg _).trans (hx i))

lemma poly_ofFn {k : ℕ} (i : Fin k → Fin 3) : poly (List.ofFn i) = monomial i := by
  funext x
  simp [poly, List.map_ofFn, List.prod_ofFn, monomial, Function.comp_def]

namespace Mesh

variable (g : Mesh)

def approxProduct : List (Fin 3) → Point → Point → ℝ
  | [] => ramp g.h
  | i :: s => fun z x => g.step i (fun w => approxProduct s w x) z

lemma approx_bound (s : List (Fin 3)) (x z : Point) :
    |g.approxProduct s z x| ≤ g.h * (5*g.L) ^ s.length := by
  have hl := g.positive
  have hh := g.pos
  induction s generalizing z with
  | nil =>
    obtain ⟨ha,hb⟩ := ramp_bounds hh.le z x
    simpa only [approxProduct, abs_of_nonneg ha, List.length_nil, pow_zero, mul_one] using hb
  | cons i s ih =>
    rw [approxProduct, List.length_cons, pow_succ (5*g.L) s.length]
    refine (g.step_bound i ih z).trans ?_
    nlinarith only [show 0 ≤ g.L * g.h * (5*g.L)^s.length by positivity]

lemma approx_error (s : List (Fin 3)) {x : Point} (hx : ∀ i, |x i| ≤ g.L) (z : Point) :
    |g.L * (g.approxProduct s z x - poly s x * ramp g.h z x)| ≤
      g.h ^ 2 * (5*g.L) ^ s.length := by
  have hl := g.positive
  have hh := g.pos
  induction s generalizing z with
  | nil => simp [approxProduct, poly, sq_nonneg]
  | cons i s ih =>
    have h₁ := g.step_bound i ih z
    rw [step_linear] at h₁
    have h₂ := g.ramp_sum z x i (hx i)
    have hp := (poly_bound s hx).trans
      (pow_le_pow_left₀ hl.le (by linarith : g.L ≤ 5*g.L) s.length)
    have h₃ := mul_le_mul_of_nonneg_left
      (mul_le_mul hp h₂ (abs_nonneg _) (by positivity)) hl.le
    rw [← abs_mul] at h₃
    nth_rw 1 [← abs_of_pos hl] at h₃
    rw [← abs_mul] at h₃
    have h₄ : g.step i (fun w => poly s x * ramp g.h w x) z =
        poly s x * (g.L * ramp g.h z x -
          g.h * ∑ j ∈ range g.n, ramp g.h (capAt i (g.grid j) z) x) := by
      rw [step, ← Finset.mul_sum]
      ring
    rw [h₄] at h₁
    rw [approxProduct, show poly (i :: s) x = x i * poly s x by simp [poly],
      List.length_cons, pow_succ (5*g.L) s.length]
    rw [abs_le] at h₁ h₃ ⊢
    have hn : 0 ≤ g.L * g.h ^ 2 * (5*g.L)^s.length := by positivity
    constructor <;> linarith only [h₁.1, h₁.2, h₃.1, h₃.2, hn]

lemma high_error (s : List (Fin 3)) {x z : Point} (hx : ∀ i, |x i| ≤ g.L)
    (hz : ∀ i, g.L ≤ z i) :
    |g.L * (g.approxProduct s z x - g.h * poly s x)| ≤
      g.h ^ 2 * (5*g.L) ^ s.length := by
  have ho (i : Fin 3) : x i - z i ≤ 0 :=
    sub_nonpos.mpr ((le_abs_self _).trans ((hx i).trans (hz i)))
  have hr : ramp g.h z x = g.h := by
    rw [ramp_eq g.pos.le, offer, max_eq_left (max_le (ho 0) (max_le (ho 1) (ho 2))),
      sub_zero, max_eq_right g.pos.le]
  simpa only [hr, mul_comm (poly s x) g.h] using g.approx_error s hx z

end Mesh

end TetrominoDeposition.Endgame.Three
