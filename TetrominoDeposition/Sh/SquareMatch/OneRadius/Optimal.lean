/- Le Chen. Joining attaining pieces at either face and keeping the comparison score. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Values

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

open Refill (cost)
open Shells.CuttingPlanarity
open Shells.Variables (on_first on_last nearTime nearSite time_mono before_layer after_layer
  before_after earlier cut_cut)
variable {s t : Board} {J : Bool} {p q : History} {i j k : ℤ}
  {d u : Layer} {l m x y : ℝ}

structure Exact (s : Board) (J : Bool) (d : Layer) (i : ℤ) (m : ℝ)
    (p : History) (l : ℝ) : Prop where
  run : s.Runs J p l
  high : m ≤ l + pay p
  active : p.On none d
  site : p.site d = i
  entry : s.base.entry d J i = ↑(l + front p d)
  exit : s.base.exit d i = ↑(back p d)

lemma exact_of (H : Around s.base s.axis) (h : Priced s J p m)
    (hd : p.On none d) (hi : p.site d = i) :
    ∃ q l, Exact s J d i m q l := by
  obtain ⟨l,hp,hm⟩ := h
  have h₀ := hd.2.2.trans_eq hp.1.2.2
  obtain ⟨he,hf⟩ := both_bounds H hp hd
  rw [hi] at he hf
  have hn : s.base.entry d J i ≠ ⊥ := fun eq =>
    WithBot.coe_ne_bot (le_bot_iff.mp (he.trans_eq eq))
  obtain ⟨x,u,eu,hu,⟨j,hj,hx⟩,huj⟩ := Vacancy.attained H.1.1 _ hn
  obtain ⟨y,ev,hv⟩ := cont_max H.1.1 (after_span s hd.1 h₀) (s.base.o.2+i)
  obtain ⟨w,hw,hwi,hy⟩ := hv.1
  change s.base.entry d J i = ↑x at eu
  change s.base.exit d i = ↑y at ev
  rw [eu,WithBot.coe_le_coe] at he
  rw [ev,WithBot.coe_le_coe] at hf
  have h₁ : (localPath s.base u).Across s.axis none (first s.base) d := by
    apply H.inward h₀
    rw [place_first H.1]
    exact hu
  have h₂ : (localPath s.base w).Across s.axis none d (last s.base) := by
    apply H.inward le_rfl
    rw [place_last]
    exact hw
  have h₃ : (localPath s.base u).finish = i := by rw [local_finish,huj]; omega
  have h₄ : (localPath s.base w).start = i := by
    change w.start - s.base.o.2 = i
    rw [hwi]
    omega
  let z := (localPath s.base u).join (localPath s.base w)
  let b := (s.base.cls J).offer j
  have hq : s.Runs J z b :=
    ⟨stitch h₁ h₂ (h₃.trans h₄.symm),j,congrArg (· - s.base.o.2) hj,rfl⟩
  have hz : z.On none d :=
    ⟨hd.1,hq.1.2.1.le.trans (hp.1.2.1.symm.le.trans hd.2.1),
      hd.2.2.trans (hp.1.2.2.le.trans hq.1.2.2.symm.le)⟩
  have hz' : z.site d = i := by
    unfold z
    rw [join_left h₁.1 h₂.1 (h₁.2.2.trans h₂.2.1.symm) h₁.2.2.symm.le,← h₁.2.2]
    exact h₃
  have ht : b + pay z = x + y := by
    unfold z b
    rw [pay_join,localPath,localPath,carry_pay,carry_pay,hx,hy,add_assoc]
  obtain ⟨hl,hr⟩ := both_bounds H hq hz
  rw [hz',eu,WithBot.coe_le_coe] at hl
  rw [hz',ev,WithBot.coe_le_coe] at hr
  have hs := total_pay hq.1.1 d
  refine ⟨z,b,hq,by linarith only [hm,he,hf,ht,total_pay hp.1.1 d],hz,hz',?_,?_⟩
  · exact eu.trans (congrArg (fun a : ℝ => (a : WithBot ℝ)) (by linarith))
  exact ev.trans (congrArg (fun a : ℝ => (a : WithBot ℝ)) (by linarith))

end TetrominoDeposition.Sh.SquareMatch.Join
