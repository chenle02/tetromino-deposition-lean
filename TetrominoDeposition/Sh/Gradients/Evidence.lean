/-
Le Chen. I12c. Control of both faces implies all the positive-cut conclusions. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Gradients.Pieces
public import TetrominoDeposition.Sh.Gradients.Probe

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Cuts.Gradient

open Graphical (Counts Time good Clocks)
open Shells
open Shells.Variables (Scales)
open Anchor (pre post Span)
open Witness (Datum)

universe u

variable {n : Counts} {a b c : Layer} {i j x y : ℤ} {d : Data} {S : Scales}
  {p q : History} {H t : Time} {v K R L : ℝ}

open Witness

lemma bounds (U : UprightPaths.{u}) (hc : d.Control n K R) (hK : 0 ≤ K) (hR : 0 ≤ R)
    {o : Exchange.Cut} (hq : (d.atCut n o).Quiet) : (d.atCut n o).Bounds K R := by
  let w := d.atCut n o
  have hr : w.r ≤ d.H := (cut_range hq).2.le
  obtain ⟨h,F,hF,hg⟩ := hc (pre w.r) (pre_span hr) (terminal w.r)
  refine ⟨hK,hR,?_,?_⟩
  · intro p hp hs
    exact h p hp (hs.imp_right fun ⟨k,hk⟩ => ⟨k,hk.symm⟩)
  · intro i j hi hij
    have ht := hg i j hi hij
    rw [agrees U hq.1 (hF i),agrees U hq.1 (hF j)] at ht
    exact ht

lemma slack {n H P D : ℝ} (hn₁ : 1 ≤ n) (hn : 40 ≤ Real.log (2+n)) (hh : n ≤ H)
    (hp : 0 < P) (hd : P+1 ≤ D) :
    4*(5*Real.log (2+n)^P+5) ≤ Real.log (2+H)^D := by
  have hl : 0 < Real.log (2+n) := by linarith
  have he := Real.one_le_rpow (show 1 ≤ Real.log (2+n) by linarith) hp.le
  calc
    _ ≤ Real.log (2+n)^P * Real.log (2+n) := by nlinarith
    _ = Real.log (2+n)^(P+1) := by rw [Real.rpow_add hl,Real.rpow_one]
    _ ≤ Real.log (2+n)^D := Real.rpow_le_rpow_of_exponent_le (by linarith) hd
    _ ≤ Real.log (2+H)^D := by
      exact Real.rpow_le_rpow hl.le (Real.log_le_log (by linarith) (by linarith)) (by linarith)

lemma consequences (U : UprightPaths.{u}) (s : Strict) (pC : PriceCap) (ps : Paths)
    {P : ℝ} (hp : 0 < P) (hn₁ : 1 ≤ d.n) (hn : 40 ≤ Real.log (2+d.n)) (hh : d.n ≤ d.H)
    (hK : 0 ≤ K) (hc : d.Control n K (Real.log (2+d.n)^P)) (o : Exchange.Cut)
    (hq : (d.atCut n o).Quiet) :
    let w := d.atCut n o
    let r := Real.log (2+d.n)^P
    w.Bounds K r ∧ (w.Positive → d.Evidence n o r (P+1)) := by
  have h₀ : 0 < Real.log (2+d.n) := by linarith
  have hr := Real.rpow_pos_of_pos h₀ P
  have hb := bounds U hc hK hr.le hq
  refine ⟨hb,fun pos => ?_⟩
  obtain ⟨hx,⟨p,q,hp',hq',ha⟩,he⟩ := ps _ hq pos _ _ hb
  exact ⟨(s _ hq pos).1,hx,(pC _ hq pos).2.1,⟨p,q,hp',hq',ha⟩,he,
    fun _ hd => counted U hq hp' hq' ha (slack hn₁ hn hh hp hd) (by linarith)⟩

end TetrominoDeposition.Sh.Upright.Cuts.Gradient
