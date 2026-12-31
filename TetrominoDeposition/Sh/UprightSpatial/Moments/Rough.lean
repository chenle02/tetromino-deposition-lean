/-
Le Chen. I8b. Book, Chapter 20. Comparison of both missing offers against the pre-launch
totals.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Identity
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Survivor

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

/-- Y bounds the three relevant gradients plus the maximal single move.
The quantities u, w, M, G and G' here are in cells. -/
lemma arithmetic {u w M G G' L R D Y : ℝ}
    (hL : |L-R| ≤ 4*(Y-1)) (hD : |D-L| ≤ 4*(Y-1))
    (hu : u+L ≤ M) (hw : w+R ≤ M) (hG : M-4*Y ≤ G) (hG' : M-4*Y ≤ G') :
    let B := max (min (u+3) w + (if w ≤ u+3 then R else L) - G) 0 +
      max (min u (w+3) + (if u < w+3 then D else L) - G') 0
    B/4 ≤ 6*Y ∧ (0 < B/4 → M ≤ u+L + 4*(4*Y) ∧ M ≤ w+R + 4*(4*Y)) := by
  have hy : 1 ≤ Y := by linarith [abs_nonneg (L-R)]
  obtain ⟨hl,hr⟩ := abs_le.mp hL
  obtain ⟨_,hd⟩ := abs_le.mp hD
  let b := min (u+3) w + (if w ≤ u+3 then R else L) - G
  let c := min u (w+3) + (if u < w+3 then D else L) - G'
  have bx : b ≤ u + L + 12*Y - M ∧ b ≤ w + R + 12*Y - M := by
    unfold b
    split <;> constructor <;>
      linarith only [min_le_left (u+3) w,min_le_right (u+3) w,hG,hl,hr,hy]
  have cx : c ≤ u + L + 12*Y - M ∧ c ≤ w + R + 12*Y - M := by
    unfold c
    split <;> constructor <;>
      linarith only [min_le_left u (w+3),min_le_right u (w+3),hG',hd,hr,hy]
  change (max b 0 + max c 0)/4 ≤ 6*Y ∧ _
  constructor
  · have hb : max b 0 ≤ 12*Y := max_le (by linarith only [bx.1,hu]) (by linarith)
    have hc : max c 0 ≤ 12*Y := max_le (by linarith only [cx.2,hw]) (by linarith)
    linarith only [hb,hc]
  · intro h
    change 0 < (max b 0 + max c 0)/4 at h
    have he : 0 < b ∨ 0 < c := by
      by_contra! hn
      rw [max_eq_right hn.1,max_eq_right hn.2] at h
      norm_num at h
    rcases he with h | h <;> constructor <;> linarith only [h,bx.1,bx.2,cx.1,cx.2,hy]

lemma reached_total (hx : good x) (hst : s ≤ t)
    (he : joint (arrival x t s n a i) ≠ ⊥) :
    let u := (fArr x edgeMarks s t (offers n) a i).unbotD 0
    cells (total x t s n a i) = ↑(u + 4 * free x s i : ℝ) := by
  intro u
  have hne : fArr x edgeMarks s t (offers n) a i ≠ ⊥ := by
    rw [joint_arrival hx hst,Ne,cells_eq_bot]
    exact he
  obtain ⟨q,hq⟩ := WithBot.ne_bot_iff_exists.mp hne
  unfold u
  rw [← total_cells hx hst,continuation hx,← hq,WithBot.unbotD_coe,WithBot.coe_add]

lemma gap (hx : good x) (hst : s ≤ t) (n : ℕ) (a i : ℤ) {u : ℝ}
    (he : cells (total x t s n a i) = ↑u) :
    u ≤ 4 * optimum x t n a ∧ ∀ h : ℝ, 4 * optimum x t n a ≤ u + 4*h →
      ∀ j, total x t s n a j ≤ total x t s n a i + (h : WithBot ℝ) := by
  have hm := (Gains.peak hx hst n a).2
  constructor
  · apply WithBot.coe_le_coe.mp
    rw [← he,← cells_coe]
    exact strict.monotone (hm (mem_range_self i))
  · intro h hl j
    refine (hm (mem_range_self j)).trans (strict.le_iff_le.mp ?_)
    rw [cells_coe,cells_add,he,cells_coe,← WithBot.coe_add]
    exact WithBot.coe_le_coe.mpr hl

end TetrominoDeposition.Sh.UprightSpatial.Moments.Insertion
