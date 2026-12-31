/- Le Chen. Exact scores for the six options, including the site before a shift. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Ordinary

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Exchange.Match (Bounds Radii Sizes)
variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'} {a : g.Last}
  {S : Scales} {v r D h R : ℝ} {s sk sl t : Board} {q qk ql : Bool → History}
  {b bk bl : Bool → ℝ}
  {X : AxisZ} {Q : Set (ℝ × Tag)} {σ a₀ a₁ : Fin 4 → ℝ} {z : Walk} {J : Bool}

open Shells.Variables (time_mono nearTime nearSite earlier before_layer after_layer
  on_first on_last before_after)
open Shells.CuttingPlanarity
open Refill (cost)

namespace Stage
variable (P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl)
include P

lemma fit : (windows S r D h f.w).Fits t.base :=
  fits P.size.r_pos ⟨P.pos,P.short.trans_lt g.sixteenth⟩ P.span.1 P.span.2 P.around.1

lemma optional {opt : ZeroOption} {p u : History} {i : ℤ} {x : ℝ}
    (ho : opt ∈ sixOptions) (hu : t.base.Runs opt J p i u x) :
    ∃ z, Walk.Runs sk t.axis J z ∧ z.score = x ∧ z.left = localPath t.base p ∧
      z.right = localPath t.base u ∧ |((i - t.base.o.2 : ℤ) : ℝ) - z.left.finish| ≤ 1 := by
  have hl := prefix_path P.around hu
  have hr := suffix_path P.around hu
  rw [P.ends.1] at hl
  rw [P.ends.2] at hr
  obtain ⟨_,_,_,j,b,rfl,⟨k,hk,rfl⟩,hm,hq,rfl⟩ := hu
  obtain ⟨j',b',he,hj⟩ := ho
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
  let e : ℝ := if j = some (p.finish - t.base.o.2) then 1 else 0
  refine ⟨⟨_,_,e,(t.base.cls J).offer k⟩,⟨hl,hr,?_,
    (P.offers _ _).mp ⟨k,congrArg (· - t.base.o.2) hk,rfl⟩⟩,?_,rfl,rfl,?_⟩
  · refine ⟨j,b,i - t.base.o.2,hj,?_,?_,?_⟩
    · change (if j = some (localPath t.base p).finish then
        |i - t.base.o.2 - (localPath t.base p).finish| ≤ 1
        else i - t.base.o.2 = (localPath t.base p).finish)
      rw [local_finish,sub_sub_sub_cancel_right]
      split at hm <;> simp_all only [ite_true,ite_false,sub_left_inj]
    · change u.start - t.base.o.2 = _
      rw [hq]
      cases b <;> simp
      omega
    · change e = if j = some (localPath t.base p).finish then 1 else 0
      rw [local_finish]
  · change (t.base.cls J).offer k + pay (localPath t.base p) + e + pay (localPath t.base u) = _
    rw [localPath,localPath,carry_pay,carry_pay]
  · change |((i - t.base.o.2 : ℤ) : ℝ) - (localPath t.base p).finish| ≤ 1
    rw [local_finish]
    suffices |(i-t.base.o.2) - (p.finish-t.base.o.2)| ≤ 1 by exact_mod_cast this
    rw [sub_sub_sub_cancel_right]
    split at hm
    · exact hm
    simp [hm]

end Stage

end TetrominoDeposition.Sh.SquareMatch.Join
