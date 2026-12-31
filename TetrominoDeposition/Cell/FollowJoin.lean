/-
Le Chen. Parent choices on the line, path order and coalescence. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.SelectedParent

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {C D : Parents} {s r t u v : Time}
  {w a d : Set Time} {x y z c e : ℤ} {l m : List ℤ} {k : ℕ}

lemma follow_join (sep : ∀ u ∈ a, ∀ v ∈ d, u < v)
    (hl : follows n C d y l) (he : follows n C a (y+l.sum) m) :
    follows n C (a ∪ d) y (l ++ m) := by
  induction l generalizing d y with
  | nil =>
    rw [List.sum_nil,add_zero] at he
    cases m with
    | nil => exact fun u hu hr => hu.elim (fun h => he u h hr) (fun h => hl u h hr)
    | cons c m =>
      obtain ⟨u,hu,hr,last,hc,ht⟩ := he
      have eq : (a ∪ d) ∩ Iio u = a ∩ Iio u := by
        ext t
        exact ⟨fun h => ⟨h.1.resolve_right (fun hd => (sep u hu t hd).not_gt h.2),h.2⟩,
          fun h => ⟨.inl h.1,h.2⟩⟩
      refine ⟨u,.inl hu,hr,?_,hc,by rw [eq]; exact ht⟩
      exact fun v hv hg => hv.elim (fun h => last v h hg) (fun h => (hl v h hg).elim)
  | cons c l ih =>
    obtain ⟨u,hu,hr,last,hc,ht⟩ := hl
    rw [List.sum_cons,←add_assoc] at he
    have eq : (a ∪ d) ∩ Iio u = a ∪ (d ∩ Iio u) := by
      ext t
      exact ⟨fun h => h.1.imp_right (fun hd => ⟨hd,h.2⟩),
        fun h => h.elim (fun ha => ⟨.inl ha,sep t ha u hu⟩) (fun hd => ⟨.inr hd.1,hd.2⟩)⟩
    refine ⟨u,.inr hu,hr,?_,hc,?_⟩
    · exact fun v hv hg => hv.elim (fun h => (sep v h u hu).le) (fun h => last v h hg)
    · rw [eq]
      exact ih (fun i hi j hj => sep i hi j hj.1) ht he

end TetrominoDeposition.Cell
