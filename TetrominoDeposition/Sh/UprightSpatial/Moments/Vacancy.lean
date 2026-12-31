/-
Le Chen. I8b. Book, Chapter 20. The weighted contact bound uses the same two adjacent
sites as I7.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Rough

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal Classical

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.Insertion

open Graphical Upright Bar
open BarTest (free)

variable {x : Counts} {s t : Time} {n : ℕ} {a i : ℤ}

theorem vacancy.{u} (hg : BarExcessGain.{u}) : Vacancy.{u} := by
  refine ⟨fun Ω _ P _ N hc t _ n hn a => identity hg hc t hn a,?_⟩
  intro x hx _ t s hst n hn a i hi p f Y
  let k := cut p
  have h : 0 ≤ Y - 1 := by
    unfold Y roughness
    dsimp only
    rw [add_sub_cancel_left]
    exact (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  by_cases ha : left (p k) ∧ (p (k+1)).1 < (p (k+1)).2
  case neg =>
    have hz : gainAt x t s n a = 0 := by rw [gainAt,ite_eq_right ha]
    rw [hz]
    exact ⟨by linarith,fun e => (lt_irrefl _ e).elim⟩
  let u := (fArr x edgeMarks s t (offers n) a k).unbotD 0
  let w := (fArr x edgeMarks s t (offers n) a (k+1)).unbotD 0
  have h₀ := reached_total (i := k) (n := n) (a := a) hx hst (by
    change max (p k).1 (p k).2 ≠ ⊥
    rw [max_eq_left ha.1.2]
    exact ha.1.1)
  have h₁ := reached_total (i := k+1) (n := n) (a := a) hx hst (by
    change max (p (k+1)).1 (p (k+1)).2 ≠ ⊥
    rw [max_eq_right ha.2.le]
    exact (bot_le.trans_lt ha.2).ne')
  have h₀' := gap hx hst n a k (u := u+4*f k) h₀
  have h₁' := gap hx hst n a (k+1) (u := w+4*f (k+1)) h₁
  let d := fun j => |f (j+1) - f j|
  have hd : max (max (d (i-1)) (d i)) (max (d (k-1)) (d k)) ≤ Y-1 := by
    change _ ≤ (1+max (max (d (i-1)) (d i)) (max (d (k-1)) (d k)))-1
    rw [add_sub_cancel_left]
  obtain ⟨⟨hi',_⟩,hD,hL⟩ := (show (d (i-1) ≤ Y-1 ∧ d i ≤ Y-1) ∧
      d (k-1) ≤ Y-1 ∧ d k ≤ Y-1 by simpa only [max_le_iff] using hd)
  dsimp only [d] at hi' hD hL
  rw [sub_add_cancel] at hi' hD
  have hG (z : ℤ) : 4 * optimum x t n a - 4*Y ≤ base x s t n a z := by
    refine le_trans ?_ (base_lower hx hst z hi)
    change _ ≤ 4 * optimum x t n a - 4 * |f i - f (i-1)|
    linarith
  have hR : |4*f k - 4*f (k+1)| ≤ 4*(Y-1) := by
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hL (by norm_num)
  have hD' : |4*f (k-1) - 4*f k| ≤ 4*(Y-1) := by
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hD (by norm_num)
  let X := max (min (u+3) w + (if w ≤ u+3 then 4*f (k+1) else 4*f k) - base x s t n a k) 0 +
    max (min u (w+3) + (if u < w+3 then 4*f (k-1) else 4*f k) - base x s t n a (k+1)) 0
  have he : gainAt x t s n a = X/4 := by
    rw [gainAt,ite_eq_left ha]
    change tieGain x s t (offers n) a k / 4 = _
    have hl := (left_iff hx hst n a k).mpr ha.1
    have hr := (right_iff hx hst n a (k+1)).mpr ha.2
    simp only [tieGain,hl,hr,and_self,ite_true,uVal,wVal,continuation hx,WithBot.unbotD_coe]
    change (max (min (u+3) w + 4*f (if w ≤ u+3 then k+1 else k) - base x s t n a k) 0 +
      max (min u (w+3) + 4*f (if u < w+3 then k-1 else k) - base x s t n a (k+1)) 0)/4 = X/4
    unfold X
    split_ifs <;> rfl
  have H := arithmetic (u := u) (w := w) hR hD' h₀'.1 h₁'.1 (hG k) (hG (k+1))
  rw [he]
  refine ⟨H.1,fun hpos => ?_⟩
  obtain ⟨hL',hR'⟩ := H.2 hpos
  exact ⟨k,.inl ⟨ha.1.1,ha.1.2,ha.2⟩,fun j => ⟨h₀'.2 _ hL' j,h₁'.2 _ hR' j⟩⟩

end TetrominoDeposition.Sh.UprightSpatial.Moments.Insertion
