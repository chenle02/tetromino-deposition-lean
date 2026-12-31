/- Le Chen. V.2. Cut at pre-faces and charge each decision exactly once. -/
module

public import TetrominoDeposition.Sh.CutMass.MeetingsTarget
public import TetrominoDeposition.Sh.Anchor.Insert
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Assembly

open Graphical Shells Anchor
open Shells.Variables (Scales)
open Sh.SlabCost (cost)

open CuttingPlanarity

variable {a r v W : ℝ} {m : ℕ} {n : Counts} {p : History}

lemma pre_mono {x y : ℝ} (h : x ≤ y) : before x ≤ before y := by
  rcases h.eq_or_lt with rfl|hl
  · exact le_rfl
  · exact Prod.Lex.le_iff.mpr (.inl hl)

lemma front_mem (a : ℝ) (hr : 0 < r) (i : Fin m) :
    front a r i ∈ Icc (before a) (before (a+m*r)) :=
  ⟨pre_mono (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hr.le)),
    pre_mono (by gcongr; exact i.isLt.le)⟩

lemma panel_sum (hr : 0 < r) {centres : Fin m → ℤ} {L : Fin m → ℝ}
    (hp : path n (before a) (before (a+m*r)) p)
    (hw : ∀ i, |(p.site (front a r i) : ℝ) - centres i| ≤ W)
    (hmin : ∀ i q, path n (front a r i) (before (a+i.val*r+r)) q →
      |(q.start : ℝ) - centres i| ≤ W → L i ≤ cost v q) :
    ∑ i, L i ≤ cost v p := by
  induction m generalizing p with
  | zero =>
    have he : p.first = p.last := by rw [hp.2.1,hp.2.2]; simp
    have hs : p.steps = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun e h => ?_
      have hb := step_bounds hp.1 h
      exact (hb.1.trans_le hb.2).ne he
    simp [SlabCost.cost,History.duration,he,pay,hs]
  | succ m ih =>
    let b := before (a+m*r)
    let d := before (a+(↑(m+1):ℝ)*r)
    have hb : b ∈ Icc (before a) d := by
      exact front_mem a hr (Fin.last m)
    obtain ⟨hl,hu,_⟩ := cut_path hp (c := b) (pre_layer _ _) hb
    have hleft : ∑ i : Fin m, L i.castSucc ≤ cost v (p.restrict (before a) b) := by
      refine ih (centres := fun i => centres i.castSucc) hl (fun i => ?_)
        (fun i => hmin i.castSucc)
      rw [site_piece hp.1.2.2.2.1 (front_mem a hr i)]
      exact hw i.castSucc
    have hright : L (Fin.last m) ≤ cost v (p.restrict b d) := by
      have he : before (a+(↑(Fin.last m).val:ℝ)*r+r) = d := by
        unfold d
        rw [Fin.val_last,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]
      exact hmin (Fin.last m) (p.restrict b d) (by rw [he]; exact hu) (hw (Fin.last m))
    rw [Fin.sum_univ_castSucc]
    refine (add_le_add hleft hright).trans_eq ?_
    have he := pay_split hp (on_path hp (c := b) (pre_layer _ _) hb)
    change cost v (p.restrict (before a) b) + cost v (p.restrict b d) = cost v p
    unfold SlabCost.cost History.duration
    rw [he,hp.2.1,hp.2.2]
    change v * (time b - time (before a)) - pay (p.restrict (before a) b) +
      (v * (time d - time b) - pay (p.restrict b d)) =
      v * (time d - time (before a)) - (pay (p.restrict (before a) b) + pay (p.restrict b d))
    ring

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Assembly
