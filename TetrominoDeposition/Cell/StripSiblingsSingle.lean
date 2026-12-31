/-
Le Chen. A field that ignores its siblings can be read after one insertion. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripSiblingsFixed
public import TetrominoDeposition.Cell.StripSiblingsSection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripSiblings

variable {n : ℕ} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma single (X : Fin n → Film → Film → Film)
    (hx : ∀ i, MeasurePreserving (uncurry (X i)) (ρ.prod ρ) ρ)
    (comm : ∀ i j, i ≠ j → ∀ f g h, X i (X j f h) g = X j (X i f g) h)
    (k : Fin n) {D : Film → ℝ} (hi : ∀ i, k ≠ i → unchanged ρ (X i) D) :
    ∀ᵐ p ∂ρ.prod (sample ρ n), D (insertChildren X p) = D (X k p.1 (p.2 k)) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    have ha := advance_mp (hx 0) n
    cases k using Fin.cases with
    | zero =>
      have ht := insert_fixed (fun i : Fin n => X i.succ) (fun i => hx i.succ)
        (fun i => hi i.succ (Fin.succ_ne_zero i).symm)
      filter_upwards [ha.quasiMeasurePreserving.ae ht] with p hp
      rw [insert_succ]
      exact hp
    | succ k =>
      have ht := ih (fun i : Fin n => X i.succ) (fun i => hx i.succ)
        (fun i j hij => comm i.succ j.succ (fun e => hij (Fin.succ_injective _ e))) k
        (fun i h => hi i.succ (fun e => h (Fin.succ_injective _ e)))
      have hm := (insertFirst_mp (hx k.succ)).comp (triple_mp ρ k)
      filter_upwards [ha.quasiMeasurePreserving.ae ht,
        hm.quasiMeasurePreserving.ae (hi 0 (Fin.succ_ne_zero k))] with p hp hp'
      rw [insert_succ]
      refine hp.trans ?_
      change D (X k.succ (X 0 p.1 (p.2 0)) (p.2 k.succ)) = _
      rw [comm k.succ 0 (Fin.succ_ne_zero k)]
      exact hp'

end StripSiblings

end TetrominoDeposition.Cell
