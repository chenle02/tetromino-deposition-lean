/-
Le Chen. The one-sided crossing bound on every shorter suffix grid. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.MissedCross
public import TetrominoDeposition.Ages.StopSum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {G : Finset ℝ} {w V e r K B ε Q : ℝ} {F : Finset ℤ}

lemma grid_cross (h : LineInput.{v}) (hk : X.KernelInput)
    (ho : X.OneSite r w V K ε) (hB : 0 < B) (hK : K ≤ B) (hε : ε ≤ 1/2)
    (hr : 0 ≤ r) (he : 0 ≤ e)
    (hg : ∀ p ∈ G, p ∈ Icc 0 e) (hs : ∀ p ∈ G, p ≤ r)
    (hf : ∀ a, X.law.real {ω | ∃ y ∈ F, 3*B < X.score a r w y ω - r*V} ≤ Q) :
    X.law.real (⋃ p : G, X.highAt e w V (5*B) F p) ≤ 2*Q := by
  rw [X.cross_law h hg hr]
  let A := fun p : G => X.highAt (e+r) w V (5*B) F p
  let D := X.highAt (e+r) w V (3*B) F r
  have hge (p) (hp : p ∈ G) : p ∈ Icc (0:ℝ) (e+r) :=
    ⟨(hg _ hp).1,(hg _ hp).2.trans (le_add_of_nonneg_right hr)⟩
  have hm (p : G) : X.Reads (X.future (e+r-p)) (firstOn A p) :=
    firstHigh_reads h hk hge w V (5*B) F p
  have hn (p : G) := (hm p).nullSet (X.clock_cut h _).2.1
  have hc (p : G) :
      X.law.real (firstOn A p ∩ Dᶜ) ≤ ε * X.law.real (firstOn A p) :=
    missed_cross h hk ho hB hK (le_add_of_nonneg_left he)
      ⟨(hg _ p.property).1,hs _ p.property⟩ (hm p) (fun _ h' => h'.1)
  have ht := stop_compare hn hc
  have hd : X.law.real D ≤ Q := hf (e+r-r)
  change X.law.real (⋃ p, A p) ≤ 2*Q
  linarith only [ht,hd,mul_le_mul_of_nonneg_right hε
    (show 0 ≤ X.law.real (⋃ p, A p) from measureReal_nonneg)]

end Diagram

end TetrominoDeposition.Ages
