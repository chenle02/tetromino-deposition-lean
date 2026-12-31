/-
Le Chen. Probability of a low central score on any finite suffix grid. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.LowStopCut
public import TetrominoDeposition.Ages.RiseTail
public import TetrominoDeposition.Ages.StopSum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {η u r l H ξ A B : ℝ}

lemma low_bound (h : LineInput.{v}) (hk : X.KernelInput) (ht : X.TestAt η u r l H)
    (hH : 0 < H) (hl : 0 < l) (hB : H ≤ B) (hb : X.BoxTail u r l ξ B)
    (hA : 128 ≤ A) (hexp : Real.exp 6 * Real.exp (-A) ≤ 1/32)
    (hpre : ∀ a : ℝ, 0 ≤ a → ∀ s ∈ Icc 0 r, ∀ d : ℝ,
      X.law.real (X.prefixHigh a s u l B A d) ≤ 1/32) :
    X.LowBound u r (A*B) := by
  intro e s hs he G hg y
  let E := fun p : G => X.lowAt e u (A*B) y p
  let D := X.lowAt e u (A*B/4) y s ∪ X.boxEvent e u l ξ B A s {y}
  have hge (p) (hp : p ∈ G) : p ∈ Icc (0:ℝ) e :=
    ⟨(hg _ hp).1,(hg _ hp).2.trans he⟩
  have hm (p : G) : X.Reads (X.future (e-p)) (firstOn E p) :=
    firstLow_reads h hk hge u (A*B) y p
  have hn (p : G) := (hm p).nullSet (X.clock_cut h _).2.1
  have hc (p : G) :
      X.law.real (firstOn E p ∩ Dᶜ) ≤ 1/32 * X.law.real (firstOn E p) := by
    have hp := hg p p.property
    exact missed_low h hk he hp (hm p) (fun _ h' => h'.1)
      (hpre _ (sub_nonneg.mpr he) _
        ⟨sub_nonneg.mpr hp.2,(sub_le_self _ hp.1).trans hs.2⟩ _)
  have hd := stop_compare hn hc
  have hbox : X.law.real (X.boxEvent e u l ξ B A s {y}) ≤ 1/32 := by
    refine (hb e s hs he A {y} ?_).trans hexp
    simp only [Finset.mem_singleton,forall_eq,sub_self]
    exact div_nonneg (hH.le.trans hB) hl.le
  have hlow : X.law.real (X.lowAt e u (A*B/4) y s) ≤ 2/64 := by
    refine (measureReal_mono ?_).trans
      (X.shortfall_tail h ht hH (by norm_num : (0:ℝ) < 64) hs (e-s) y)
    intro ω hω
    change X.score (e-s) s u y ω - s*X.speed u < -(A*B/4) at hω
    change X.score (e-s) s u y ω < s*X.speed u - 64*H/2
    linarith only [hω,hB,mul_le_mul_of_nonneg_right hA (hH.le.trans hB)]
  have hD : X.law.real D ≤ 2/64 + 1/32 :=
    (measureReal_union_le _ _).trans (add_le_add hlow hbox)
  change X.law.real (⋃ p, E p) ≤ 1/4
  linarith only [hd,hD]

end TetrominoDeposition.Ages.Diagram
