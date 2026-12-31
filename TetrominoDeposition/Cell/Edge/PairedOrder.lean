/-
Le Chen. The edge chord, module 10 (paired flat winners), part 2: order at the cuts. With the
same tie rule for both paths, the chosen starts keep the order of the outputs. Book, Chapter
14: "These choices preserve order at the cuts. With reversed starts, exchanging at a meeting
preserves the sum of the two scores. Both new paths must still maximize.
-/
module

public import TetrominoDeposition.Cell.Edge.PairedSel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical
open Chord

variable {g : Film}

/-- Reversed maximizing starts exchange at a meeting: if x' < x are maximizing starts into
a ≤ b (x into a, x' into b), then x' also maximizes into a and x also maximizes into b. -/
lemma win_exchange (hg : readyFilm g) {l : Time} {a b x x' : ℤ} (hab : a ≤ b)
    (hxx : x' ≤ x) (hx : isWin l a (early l g) x) (hx' : isWin l b (early l g) x') :
    isWin l a (early l g) x' ∧ isWin l b (early l g) x := by
  obtain ⟨q, hq, hqmax⟩ := (isWin_iff hg l a x).mp hx
  obtain ⟨q', hq', hq'max⟩ := (isWin_iff hg l b x').mp hx'
  obtain ⟨A, C, hA, hC, hsum⟩ := meet_exchange hg.1 (zero_le (a := l)) hab hxx hq hq'
  have hA' := hq'max x A hA
  have hC' := hqmax x' C hC
  have hCq : C = q := by omega
  have hAq : A = q' := by omega
  refine ⟨(isWin_iff hg l a x').mpr ⟨q, hCq ▸ hC, hqmax⟩,
    (isWin_iff hg l b x).mpr ⟨q', hAq ▸ hA, hq'max⟩⟩

/-- Order at the cuts: with one tie rule for both outputs, the chosen starts keep the order of the
outputs. -/
theorem order_kept (hg : readyFilm g) (c : Bool) (l : Time) {a b : ℤ} (hab : a ≤ b) :
    tsel c l (early l g) a ≤ tsel c l (early l g) b := by
  obtain ⟨ha, hamin⟩ := tsel_spec hg c l a
  obtain ⟨hb, hbmax⟩ := tsel_spec hg c l b
  by_contra hlt'
  have hlt : tsel c l (early l g) b < tsel c l (early l g) a := lt_of_not_ge hlt'
  obtain ⟨h1, h2⟩ := win_exchange hg hab hlt.le ha hb
  cases c
  · -- the leftmost choice at a is beaten by the start chosen at b
    have := hamin _ h1
    simp only [Bool.false_eq_true, ite_false] at this
    omega
  · -- the rightmost choice at b is beaten by the start chosen at a
    have := hbmax _ h2
    simp only [ite_true] at this
    omega

/-- The separation of the two paths stays nonnegative after a step. -/
lemma gap_nonneg (hg : readyFilm g) (c : Bool) (l : Time) {a b : ℤ} (hab : a ≤ b) :
    0 ≤ tsel c l (early l g) b - tsel c l (early l g) a := by
  have := order_kept hg c l hab
  omega

end TetrominoDeposition.Cell.Edge
