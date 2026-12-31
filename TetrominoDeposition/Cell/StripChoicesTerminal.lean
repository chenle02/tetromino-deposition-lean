/-
Le Chen. Variance, refinement and terminal estimates at the chosen level. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripChoicesSelect

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripChoices

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
  {T : Time} {u : ℝ} {b : Bool} {m z q A R π D : ℝ} {S W : Time → ℝ}

lemma energy (hc : MarkedClocks α ρ frames flags)
    (hw : Witness α ρ T u b m z q A R π D S W)
    (hD : 1 ≤ D) (hp : 0 < π) (hy : RampScales T R S)
    {s : Time} {j : ℕ} (hj : 0 < j) (ht : (j:Time)*s = T)
    (hr : (T:ℝ)/R ≤ (s:ℝ)) (hs : s ≤ T) :
    let G := rampTail b m z q ∘ recordScore T u
    variance (G ∘ tape) ρ ≤ pieceEnergy ρ tape G s j ∧
    pieceEnergy ρ tape G s j ≤ 4*D*A^4*π*(S T)^2 ∧
    ∀ (l : Time) (n : ℕ), 0 < n → (n:Time)*l = s →
      2*pieceEnergy ρ tape G s j ≤
        pieceEnergy ρ tape G l (j*n) + childEnergy ρ tape G s l j n := by
  intro G
  have hT : 0 < T := by exact_mod_cast hy.time
  have h := childCount α Film ρ frames flags hc T hT u _ (ramp_meas b m z q)
  dsimp only at h
  rw [show (fun f => (frames f,marks (flags f))) = tape from record_tape] at h
  obtain ⟨h₁,_,h₂,h₃⟩ := h hw.mom.1 s j hj ht
  obtain ⟨hs',_,hb⟩ := hy.piece s hr hs
  have hb' := h₃ D π A (S s) (S T) (zero_le_one.trans hD) hp.le hs'.le hb
    (fun i hi => (StripDivision.independent hc (hw.change s hr i j hi ht)).2.2)
  exact ⟨h₁,hb'.1.trans hb'.2,fun l n hn hl => (h₂ l n hn hl).1⟩

end StripChoices

end TetrominoDeposition.Cell
