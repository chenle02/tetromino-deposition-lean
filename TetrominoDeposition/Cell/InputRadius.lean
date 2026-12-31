/-
Le Chen. Two ages and the mean size of a bond on the line. Book, Chapters 8, 12 and 14. Uses
L:exchange-starts (Chapter 10).
-/
module

public import TetrominoDeposition.Cell.FlowEnds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {m : Marks} {s t : Time} {x y a b : ℤ}
  {f g h : Profile ℝ} {w : Window} {k l : ℕ} {u v : ℝ}

def reachesOut (w : Window) (y : ℤ) (r : Catalogue) (k : ℕ) :=
  k = 0 ∨ ∃ x q, k ≤ |x-y| ∧ probe w x y q r

def inputRadius (w : Window) (y : ℤ) (r : Catalogue) :=
  extent (reachesOut w y r)

lemma inputRadius_meas (w : Window) (y : ℤ) : Measurable (inputRadius w y) := by
  apply measurable_extent.comp
  refine measurable_pi_iff.mpr fun k => ?_
  apply measurable_to_prop
  simp only [preimage_singleton_true,reachesOut]
  exact (MeasurableSet.const _).union (test_exists fun _ => test_exists fun _ =>
    (MeasurableSet.const _).inter (probe_meas _ _ _ _))

lemma radius_spec (hn : good n) (hd : exactDepth n) (w : Window) (y : ℤ) (m : Marks) :
    startsNear n m w y (inputRadius w y (n,m)) ∧
    inputRadius w y (n,m) ≤ 4 * scoreDepth n y w .output := by
  let e := reachesOut w y (n,m)
  have bound : ∀ k, e k → k ≤ 4 * scoreDepth n y w .output := by
    rintro _ (rfl|⟨x,q,hk,h⟩)
    · exact Nat.zero_le _
    obtain ⟨a,⟨cs,hr⟩,_⟩ := (probe_iff hn).mp h
    obtain ⟨hb,_,hc⟩ := route_bounds _ _ _ _ _ _ _ _ hr
    have hx : cs.length ≤ scoreDepth n y w .output :=
      (hd .output outputs inputs w.val.1 w.val.2 w.property y cs.length).mp (hc .output).1
    omega
  have hs (k) : e k ↔ k ≤ inputRadius w y (n,m) := by
    refine extent_spec (e:=e) (.inl rfl) ?_ ?_
    · rintro i (h|⟨x,q,hk,h⟩)
      · omega
      · exact .inr ⟨x,q,by omega,h⟩
    · exact ⟨_,fun h => (Nat.lt_succ_self _).not_ge (bound _ h)⟩
  refine ⟨fun cs x q h => ?_,bound _ ((hs _).mpr le_rfl)⟩
  have eq := (hs (x-y).natAbs).mp (.inr ⟨x,q,by simp,
    (probe_iff hn).mpr ⟨q,⟨cs,h⟩,le_rfl⟩⟩)
  simpa using (Int.ofNat_le.mpr eq)

end TetrominoDeposition.Cell
