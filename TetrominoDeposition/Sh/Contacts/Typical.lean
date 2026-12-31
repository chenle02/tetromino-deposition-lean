/-
Le Chen. T:sh-order. The segment test on the suffix of a winner. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Gain
public import TetrominoDeposition.Sh.AnchorTestsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Contacts

open Graphical Shells
open Anchor (pre path pay)
open AnchorTest (segmentFailure)

variable {m : Counts} {u ℓ s t : Time} {p : History} {i k : ℤ} {v b : ℝ}

/-- Every suffix of the given winner, including a tied winner, is itself
optimal at the site reached before the decision on the cutting clock. -/
lemma continuation_suffix (hp : PathMaxima) (hs : ScoreMaxima) (hm : good m)
    (hst : s ≤ t) (hpath : path m (pre t) (pre 0) p) (hstart : p.start = k)
    (hpay : pay p = continuation m t k) :
    path m (pre s) (pre 0) (p.restrict (pre s) (pre 0)) ∧
    pay (p.restrict (pre s) (pre 0)) = continuation m s (p.site (pre s)) := by
  have I : pre s ∈ Icc (pre t) (pre 0) :=
    ⟨(Anchor.span_pre hst).2.2.1,(Anchor.span_pre (show 0 ≤ s from bot_le)).2.2.1⟩
  have L : IsLayer none (pre s) := .inl rfl
  obtain ⟨hl,hr,hfin,hbeg,_⟩ := Anchor.cut_path hpath L I
  refine ⟨hr,le_antisymm (pay_le_continuation hp hs hm hr) ?_⟩
  have hleft := pay_add_continuation_le hp hs hm hl
  rw [hfin,hbeg,hstart] at hleft
  rw [Anchor.pay_split hpath (Anchor.on_path hpath L I)] at hpay
  linarith only [hleft,hpay]

/-- Both conclusions concern the same actual piece used for the return
comparison. The first ℓ units of its suffix have physical window (u,u+ℓ]. -/
lemma gainPiece_typical (hp : PathMaxima) (hs : ScoreMaxima) (hm : good m)
    (ht : u + ℓ ≤ t) (hpath : path m (pre t) (pre 0) p) (hstart : p.start = k)
    (hpay : pay p = continuation m t k) (hsite : p.site (pre (u + ℓ)) = i)
    (hseg : ¬ segmentFailure m v (u + ℓ) ℓ i (b / 10^5)) :
    pay (gainPiece p u ℓ) ≤ (v + b / 10^5) * (ℓ : ℝ) ∧
      |((gainPiece p u ℓ).finish : ℝ) - i| ≤ b / 10^5 * (ℓ : ℝ) := by
  let q := p.restrict (pre (u + ℓ)) (pre 0)
  obtain ⟨hq,hmax⟩ := continuation_suffix hp hs hm ht hpath hstart hpay
  rw [hsite] at hmax
  have J : pre u ∈ Icc (pre (u + ℓ)) (pre 0) :=
    ⟨(Anchor.span_pre (show u ≤ u + ℓ from le_self_add)).2.2.1,
      (Anchor.span_pre (show 0 ≤ u from bot_le)).2.2.1⟩
  have hend : (gainPiece p u ℓ).finish = q.site (pre u) :=
    (Anchor.cut_path hq (.inl rfl) J).2.2.1
  have hno : ¬ (b / 10^5 * (ℓ : ℝ) < |((gainPiece p u ℓ).finish : ℝ) - i| ∨
      b / 10^5 * (ℓ : ℝ) < |pay (gainPiece p u ℓ) - v * (ℓ : ℝ)|) := by
    intro he
    rw [hend] at he
    apply hseg
    refine ⟨q,hq,hsite,hmax,?_⟩
    dsimp only
    rw [add_tsub_cancel_right]
    exact he
  refine ⟨?_,le_of_not_gt (fun h => hno (.inl h))⟩
  have hu := (abs_le.mp (le_of_not_gt (fun h => hno (.inr h)))).2
  linarith only [hu]

end TetrominoDeposition.Sh.Contacts
