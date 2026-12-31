/-
Le Chen. T:sh-order, I11b, P:sh-bar-count A2. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightFree.Events

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.A2

open Graphical Shells Shells.Variables

variable {e : Time} {s : ℝ}

/-- The physical start of the backward piece at cut l. -/
def clock (l : Grid e s) : Time := (-l.val).toNNReal

lemma clock_cast (l : Grid e s) : (clock l : ℝ) = -l.val := by
  exact Real.coe_toNNReal _ (neg_nonneg.mpr (by linarith only [l.property.1.2,show 0 ≤ (e:ℝ) from e.2]))

lemma clock_mem (l : Grid e s) : e ≤ clock l ∧ (clock l : ℝ) ≤ e + s := by
  rw [← NNReal.coe_le_coe,clock_cast]
  constructor <;> linarith only [l.property.1.1,l.property.1.2]

lemma clock_anti {l r : Grid e s} (hlr : l.val ≤ r.val) : clock r ≤ clock l := by
  rw [← NNReal.coe_le_coe,clock_cast,clock_cast]
  exact neg_le_neg hlr

lemma clock_pre (l : Grid e s) : Anchor.pre (clock l) = before l.val := by
  rw [Anchor.pre,clock_cast,neg_neg]

lemma clock_post (l : Grid e s) : Anchor.post (clock l) = after l.val := by
  rw [Anchor.post,clock_cast,neg_neg]

lemma grid_span {l r : Grid e s} (hlr : l.val ≤ r.val) :
    Anchor.Span (before l.val) (after r.val) := by
  rw [← clock_pre,← clock_post]
  exact ⟨.inl rfl, .inr (.inl rfl),
    (Anchor.span_pre (clock_anti hlr)).2.2.1.trans (Anchor.pre_le_post _), Anchor.post_zero _⟩

/-- Agreement on the closed slab suffices even at endpoint launches. -/
lemma same_hit {S : Scales} {v b : ℝ} {z i j : ℤ} {n m : Counts} (hn : regular n)
    (hm : regular m) {l r : Grid e s} (hlr : l.val < r.val)
    (he : ∀ x (u : Time), e ≤ u → u ≤ clock l → (ring n x u ↔ ring m x u)) :
    Hit S v s z i j l.val r.val b n → Hit S v s z i j l.val r.val b m := by
  rintro ⟨p,hp,hx,hy,hb⟩
  refine ⟨p,Anchor.transfer hn hm (grid_span hlr.le) hp ?_,hx,hy,hb⟩
  intro u h₁ h₂
  have h₃ : l.val ≤ -(u:ℝ) := Prod.Lex.monotone_fst _ _ h₁
  have h₄ : -(u:ℝ) ≤ r.val := Prod.Lex.monotone_fst _ _ h₂
  refine he _ _ (NNReal.coe_le_coe.mp ?_) (NNReal.coe_le_coe.mp ?_)
  · linarith only [h₄, r.property.1.2]
  · rw [clock_cast]; linarith only [h₃]

lemma same_hits {S : Scales} {v : ℝ} {z i j : ℤ} {n m : Counts} (hn : regular n)
    (hm : regular m)
    (he : ∀ x (u : Time), e ≤ u → (u:ℝ) ≤ (e:ℝ)+s → (ring n x u ↔ ring m x u))
    (b : ℝ) : SomeHit S v e s z i j b n ↔ SomeHit S v e s z i j b m := by
  constructor <;> rintro ⟨l,r,h,hp⟩
  · exact ⟨l,r,h,same_hit hn hm h
      (fun x u hu hu' => he x u hu ((NNReal.coe_le_coe.mpr hu').trans (clock_mem l).2)) hp⟩
  · exact ⟨l,r,h,same_hit hm hn h
      (fun x u hu hu' => (he x u hu ((NNReal.coe_le_coe.mpr hu').trans (clock_mem l).2)).symm) hp⟩

end TetrominoDeposition.Sh.Upright.A2
