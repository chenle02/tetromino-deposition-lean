/-
Le Chen. T:sh-order, I10f. Exact addition of costs across the panel cuts. Adapted from
Shells.ForceEvent. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceProofPieces

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

open Anchor (axis)
open CuttingPlanarity (cutting)

lemma panel_before {x t : ℝ} (ht : 0 < t) (hu : x+t ≤ 0) :
    panel (-(x+t)).toNNReal 1 t (before x) (before (x+t)) := by
  refine ⟨⟨.inl rfl,.inl rfl,?_,?_⟩,?_,?_⟩
  · exact Prod.Lex.toLex_mono (Prod.mk_le_mk.mpr ⟨by linarith,le_rfl⟩)
  · exact Shells.Intervals.le_after (by simpa using hu)
  · change x = _
    rw [Real.coe_toNNReal _ (neg_nonneg.mpr hu)]
    ring
  · change x+t = _
    rw [Real.coe_toNNReal _ (neg_nonneg.mpr hu),neg_neg]

lemma subpanel {x s : ℝ} {m : ℕ} (hs : 0 < s) (hu : x+m*s ≤ 0) (j : Fin m) :
    panel (-(x+j.val*s+s)).toNNReal 1 s (before (x+j.val*s)) (before (x+j.val*s+s)) := by
  have hj : (j.val:ℝ)+1 ≤ m := by exact_mod_cast j.isLt
  exact panel_before hs (by linarith [mul_le_mul_of_nonneg_right hj hs.le])

lemma total_cost {x s l v : ℝ} {m : ℕ} {n : Counts} {J : Set ℤ} {p : History}
    (hs : 0 < s) (hp : path n (before x) (before (x+m*s)) p)
    (hc : p.Confined none J)
    (h : ∀ j : Fin m, boxLoss v l (before (x+j.val*s)) (before (x+j.val*s+s)) J univ n) :
    m*l ≤ cost v p := by
  have cut := cutting (axis n)
  have on (j : ℕ) (hj : j ≤ m) : p.On none (before (x+j*s)) := by
    have h₁ : (j:ℝ)*s ≤ m*s := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hs.le
    have h₂ : 0 ≤ (j:ℝ)*s := by positivity
    refine ⟨.inl rfl,?_,?_⟩
    · rw [hp.2.1]
      exact Prod.Lex.toLex_mono (Prod.mk_le_mk.mpr ⟨by linarith,le_rfl⟩)
    · rw [hp.2.2]
      exact Prod.Lex.toLex_mono (Prod.mk_le_mk.mpr ⟨by linarith,le_rfl⟩)
  have key (j : ℕ) (hj : j ≤ m) : j*l ≤ cost v (p.restrict p.first (before (x+j*s))) := by
    induction j with
    | zero =>
      have he : before (x+(0:ℕ)*s) = p.first := by rw [hp.2.1]; simp
      rw [he,restrict_self]; simp
    | succ j ih =>
      have hj' : j < m := hj
      have h₁ := on j hj'.le
      have h₂ := on (j+1) hj
      have hle : before (x+j*s) ≤ before (x+(j+1:ℕ)*s) :=
        Prod.Lex.toLex_mono (Prod.mk_le_mk.mpr ⟨by push_cast; linarith,le_rfl⟩)
      have hq := cut_endpoints cut hp.1 h₁ h₂ hle
      have hl : l < cost v (p.restrict (before (x+j*s)) (before (x+(j+1:ℕ)*s))) := by
        apply h ⟨j,hj'⟩
        · change path n (before (x+j*s)) (before (x+j*s+s)) _
          rw [show x+j*s+s = x+(j+1:ℕ)*s by push_cast; ring]
          exact hq.1
        · rw [hq.2.1]; exact hc _ h₁
        · exact fun _ _ => mem_univ _
      rw [Ordinary.cut_sum Repetition.additive cut hp.1 (on_first hp.1) h₁ h₂ h₁.2.1 hle,
        Nat.cast_succ,add_mul,one_mul]
      rw [Nat.cast_succ] at hl
      exact add_le_add (ih hj'.le) hl.le
  have he := key m le_rfl
  rwa [← hp.2.2,full_cost cut hp.1] at he

end TetrominoDeposition.Sh.Upright.Forcing
