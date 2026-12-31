/-
Le Chen. T:sh-order, I13e–g. D2. Causal minima and simultaneous level choices. Book,
Chapter 20. Adapts Sh.AnchorCrossings.Consistent.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Links

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells Shells.CuttingPlanarity
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree More Allowed)
namespace Panels

variable {p : Panels} {l : Datum} {c C δ : ℝ}

variable {X Y : Clock} {U : p.Idx → Points} {u : ℕ → ℝ} {j : ℕ}

lemma Fit.exists_min (f : p.Fit c C δ) (hl : p.Admits l)
    (hs : p.Samples U) (hx : p.Single U X) (hi : p.input c X.1)
    (ha : Adds (p.changes l u U) X Y) (j : ℕ) (hj : j ≤ p.K) :
    ∃ x, p.minimum δ l Y.1 j x := by
  induction j with
  | zero => exact ⟨0,f.zero l Y⟩
  | succ j ih =>
    obtain ⟨x,hx'⟩ := ih (by omega)
    obtain ⟨r,hr,_⟩ := f.forward hl hs hx hi ha hj hx'
    exact f.attain hl hj hr

lemma Fit.consistent (f : p.Fit c C δ) (hl : p.Admits l)
    (hs : p.Samples U) (hx : p.Single U X) (hi : p.input c X.1) :
    ∃ (u : ℕ → ℝ) (Y : Clock), Adds (p.changes l u U) X Y ∧ u 0 = 0 ∧
      ∀ j ≤ p.K, p.minimum δ l Y.1 j (u j) := by
  choose Z hz using hs.draw f.hs hx l
  have hh (j : ℕ) (w : ℕ → ℝ) : ∃ x, (j ≤ p.K → p.minimum δ l (Z w).1 j x) ∧
      (p.K < j → x = 0) := by
    by_cases hj : j ≤ p.K
    · obtain ⟨x,hx'⟩ := f.exists_min hl hs hx hi (hz w) j hj
      exact ⟨x,fun _ => hx',by omega⟩
    · exact ⟨0,fun h => (hj h).elim,fun _ => rfl⟩
  choose F hF using hh
  obtain ⟨w,hw⟩ := Lines.consistent F (by
    intro i v w hv
    rcases le_or_gt i p.K with h | h
    · have ht := f.common hl h hs (fun _ _ _ _ => Iff.rfl) (hz v) (hz w) hv ((hF i v).1 h)
      exact ht.unique ((hF i w).1 h)
    · exact ((hF i v).2 h).trans ((hF i w).2 h).symm)
  refine ⟨w,Z w,hz w,(hw 0).trans ?_,?_⟩
  · exact ((hF 0 w).1 (Nat.zero_le _)).unique (f.zero l (Z w))
  · intro i hi'
    exact (hw i).symm ▸ (hF i w).1 hi'

lemma Fit.shared (f : p.Fit c C δ) (hl : p.Admits l)
    (hs : p.Samples U) {X' : Clock} (hx : p.Single U X')
    (he : Agree p.core X.1 X'.1) (ha : Adds (p.changes l u U) X Y)
    (hm : ∀ i ≤ p.K, p.minimum δ l Y.1 i (u i)) :
    ∃ Z, Adds (p.changes l u U) X' Z ∧ ∀ i ≤ p.K, p.minimum δ l Z.1 i (u i) := by
  obtain ⟨Z,hz⟩ := hs.draw f.hs hx l u
  exact ⟨Z,hz,fun i h => f.common hl h hs he ha hz (fun _ _ => rfl) (hm i h)⟩

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
