/-
Le Chen. The joint insertion preserves the original film law. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripSiblingsProduct

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripSiblings

variable {n : ℕ} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma insert_succ (X : Fin (n+1) → Film → Film → Film)
    (p : Film × (Fin (n+1) → Film)) :
    insertChildren X p = insertChildren (fun i : Fin n => X i.succ) (advance (X 0) p) := by
  unfold insertChildren
  rw [List.ofFn_succ, List.foldl_cons]
  have e : List.ofFn (fun i : Fin n => i.succ) =
      (List.ofFn (fun i : Fin n => i)).map Fin.succ := by rw [List.map_ofFn]; rfl
  rw [e, List.foldl_map]
  rfl

lemma insert_mp (X : Fin n → Film → Film → Film)
    (hx : ∀ i, MeasurePreserving (uncurry (X i)) (ρ.prod ρ) ρ) :
    MeasurePreserving (insertChildren X) (ρ.prod (sample ρ n)) ρ := by
  induction n with
  | zero =>
    have h : insertChildren X = Prod.fst := by funext p; simp [insertChildren]
    rw [h]
    exact measurePreserving_fst
  | succ n ih =>
    rw [show insertChildren X =
        insertChildren (fun i : Fin n => X i.succ) ∘ advance (X 0) from funext (insert_succ X)]
    exact (ih _ (fun i => hx i.succ)).comp (advance_mp (hx 0) n)

lemma insert_flag (X : Fin n → Film → Film → Film) (w : Film → ℝ)
    (hi : ∀ k f g, w (X k f g) = w f) (p : Film × (Fin n → Film)) :
    w (insertChildren X p) = w p.1 := by
  induction n with
  | zero => simp [insertChildren]
  | succ n ih =>
    rw [insert_succ, ih _ (fun i => hi i.succ)]
    exact hi 0 _ _

end StripSiblings

end TetrominoDeposition.Cell
