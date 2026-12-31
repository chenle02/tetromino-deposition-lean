/- Le Chen. A4. From Shells/Count/Exc{Escape}. Closed insertion band and square payments for
every decision. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Halves
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Cell (AxisZ Tag)
open Diameter (splice_restrict splice_start splice_before_lt_after)
open Shells.Count.Exc (Portion extra step step_window first_exit last_entry length_pos length_cut near wide edge_distance)
open Addition (gain)

namespace Exc

variable {X Y : AxisZ} {v W L u b y : ℝ} {p : History} {n : ℕ}

lemma Bounds.escape (D : Bounds X Y v W L u b y) (hs : Short Y v W L u b y n)
    (hp : Portion Y u b p) (hn : p.steps.length ≤ n)
    (hi : p.start ∈ siteWindow y (W+1)) (hj : p.finish ∈ siteWindow y (W+1))
    (he : ¬ p.Confined none (siteWindow y (3*W))) : gain v p < 0 := by
  unfold History.Confined at he
  push Not at he
  obtain ⟨a,ha,hk⟩ := he
  obtain ⟨hl,h₁,h₂⟩ := hp.left D.cutY ha
  obtain ⟨hr,h₃,h₄⟩ := hp.right D.cutY ha
  have hl₀ : 0 < (p.restrict p.first a).steps.length := by
    apply length_pos
    rw [h₁,h₂]
    exact fun h => hk (h ▸ Shells.Count.Exc.near D.width hi)
  have hr₀ : 0 < (p.restrict a p.last).steps.length := by
    apply length_pos
    rw [h₃,h₄]
    exact fun h => hk (h.symm ▸ Shells.Count.Exc.near D.width hj)
  have hh := length_cut D.cutY hp.1 ha
  obtain ⟨q,hq,hq₁,hq₂,hq₃,hq₄⟩ := D.left hs hl (by omega)
    (h₁.symm ▸ hi) (h₂.symm ▸ hk)
  obtain ⟨r,hr',hr₁,hr₂,hr₃,hr₄⟩ := D.right hs hr (by omega)
    (h₃.symm ▸ hk) (h₄.symm ▸ hj)
  have ha' : q.last = r.first := hq₁.trans hr₁.symm
  have hb : q.finish = r.start := (hq₂.trans h₂).trans (hr₂.trans h₃).symm
  have hc := D.join hq hr' ha' hb hq₃ hr₃
  rw [add_cut D.cutY hp.1 ha v]
  linarith only [hq₄,hr₄,hc,D.pos]

/-- Split at any outside layer. Each side contains at least one decision,
so both bounds needed in the escape argument apply to shorter histories. -/
lemma Bounds.short (D : Bounds X Y v W L u b y) (n : ℕ) : Short Y v W L u b y n := by
  induction n with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro q hn hq hi hj
    by_cases hc : q.Confined none (siteWindow y (3*W))
    · exact D.stay q ⟨hq.1,hq.2.1,hq.2.2,hc⟩
    · exact (D.escape ih hq (Nat.le_of_lt_succ hn) hi hj hc).le.trans D.pos.le

end Exc

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
