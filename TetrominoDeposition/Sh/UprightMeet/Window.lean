/-
Le Chen. T:sh-order, I10i, P:sh-bar-count V.2 and V.4. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.SlabSample
public import TetrominoDeposition.Sh.UprightMeet.Translate

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Graphical Shells Shells.Variables

open PanelShift
open Diameter (slab)

variable {p : History} {X : Cell.AxisZ} {n : Counts} {T : ℝ}

lemma Matches.outside (h : Matches T X n)
    (hp : path n (before (-T)) (after 0) p) : slab 0 T X (carry T p) := by
  have hh : ∀ t, -T ≤ t → t ≤ 0 → ∀ k, Launch (Anchor.axis n) t k ↔ Launch X (t+T) k := by
    intro t ht hu k
    have he := h (t+T) (by linarith) (by linarith) k
    rw [add_neg_cancel_right] at he
    exact he.symm
  have ht := translate_clock hh hp
  rw [neg_add_cancel] at ht
  exact ht

lemma Matches.inside (h : Matches T X n)
    (hp : slab 0 T X p) : path n (before (-T)) (after 0) (carry (-T) p) := by
  unfold slab at hp
  rw [zero_add] at hp
  have ht := translate_clock (r := -T) (a := 0) (b := T) (X := X) (Y := Anchor.axis n) h hp
  rw [zero_add,add_neg_cancel] at ht
  exact ht

lemma Matches.best (h : Matches T X n) {x : ℤ} {G : ℝ}
    (he : BestFrom (path n (before (-T)) (after 0)) x G) :
    BestFrom (slab 0 T X) x G := by
  obtain ⟨⟨q,hq,hx,rfl⟩,hm⟩ := he
  refine ⟨⟨carry T q,h.outside hq,hx,translate_pay T q⟩,?_⟩
  rintro _ ⟨p,hp,he,rfl⟩
  exact hm ⟨_,h.inside hp,he,translate_pay _ _⟩

lemma whole (hT : 0 < T) : inside 0 T (before (-T)) (after 0) := by
  have he : before (-T) ≤ after 0 :=
    le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (.inl (neg_neg_of_pos hT)))
  simp only [inside,Anchor.Span,Anchor.post,NNReal.coe_zero,neg_zero,zero_add]
  exact ⟨⟨.inl rfl,.inr (.inl rfl),he,le_rfl⟩,le_rfl,le_rfl⟩

lemma whole_entry {S : Scales} {v C s D y : ℝ} {p k : ℕ} (hT : 0 < T) (hD : 1 ≤ D)
    (hs : S.t₀ ≤ s) (hsT : s ≤ T)
    (hc : C * (y + Real.log (2 + T/s) + Real.log (2 + D))^k ≤ s)
    (ho : OrdinarySlab S v 1 C p k 0 T 0 y n)
    {i : ℤ} (hi : |(i:ℝ)| ≤ D * S.W T) :
    EntryBounds S v s 1 (C * (y + Real.log (2 + T/s) + Real.log (2 + D))^p)
      n (before (-T)) (after 0) i none := by
  have hd : time (after 0) - time (before (-T)) = T := by change 0 - -T = T; simp
  exact ((ho D s hD hs hc _ _ (whole hT) (hsT.trans_eq hd.symm) hd.le).1 i
    (by rwa [sub_zero])).1

end TetrominoDeposition.Sh.Upright.Trace.Meet
