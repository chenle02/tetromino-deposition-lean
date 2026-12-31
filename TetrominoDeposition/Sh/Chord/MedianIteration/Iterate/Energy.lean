/-
Le Chen. P:sh-chord A4c. The two endpoints and the energy recursion. Book, Chapters 14 and 20.
Adapted from Cell/StripChoicesTerminal and StripChoicesSteps.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Iterate.Division
public import TetrominoDeposition.Sh.Chord.MedianIteration.Division.Change

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Marked.Iterate

open Graphical Cell
open Cell.Chord hiding Film frames flags tape childChanges

variable {μ : Measure Mark} [IsProbabilityMeasure μ] {ρ : Measure Film} [IsProbabilityMeasure ρ]
  {T : Time} {u : ℝ} {b : Bool} {m z q A R π D : ℝ} {S W : Time → ℝ}

lemma energy (hc : Inputs μ ρ frames flags)
    (hw : Witness μ ρ T u b m z q A R π D S W)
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
  have h := markRamps.{0}.2.1 μ Film ρ frames flags hc T hT u _ (ramp_meas b m z q)
  obtain ⟨h₁,_,h₂,h₃⟩ := h hw.mom.1 s j hj ht
  obtain ⟨hs',_,hb⟩ := hy.piece s hr hs
  have hb' := h₃ D π A (S s) (S T) (zero_le_one.trans hD) hp.le hs'.le hb
    (fun i hi => (Marked.independent hc (hw.change s hr i j hi ht)).2.2)
  exact ⟨h₁,hb'.1.trans hb'.2,fun l n hn hl => (h₂ l n hn hl).1⟩

lemma steps {H : ℕ} {μ : Measure Mark} [IsProbabilityMeasure μ]
    {ρ : Measure Film} [IsProbabilityMeasure ρ] {T : Time} {v : ℝ → ℝ} {m₀ a u : ℝ} {b : Bool} {m z π D C₀ C : ℝ} {S W : Time → ℝ}
    (hc : Inputs μ ρ frames flags)
    (hH : 2040000 ≤ (H:ℝ)) (hD : 1 ≤ D) (hπ : 0 < π)
    (hu : DivisionAt D C₀ C H)
    (hy : RampScales T (periodRatio H) S)
    (hr : Ranges ρ T v m₀ a u C₀ (base H) (periodRatio H) π S W)
    (hw : Witness μ ρ T (m₀+u) b m z (momentOrder H) (base H) (periodRatio H) π D S W)
    (hW : ∀ l : Time, (l:ℝ) ∈ Icc ((T:ℝ)/periodRatio H) (2*T) →
      0 < W l ∧ 0 ≤ W T ∧ (periodRatio H)^4*W T + 4 < (periodRatio H)^10*(⌈W l⌉₊:ℝ)) :
    let G := rampTail b m z (momentOrder H) ∘ recordScore T (m₀+u)
    let N := 100*H
    let E := fun d => pieceEnergy ρ tape G (length H T d) (count H d)
    variance (G ∘ tape) ρ ≤ E 0 ∧ E N ≤ 4*D*(base H)^4*π*(S T)^2 ∧
    ∀ d < N,
      let J := childEnergy ρ tape G (length H T d) (length H T (d+1)) (count H d) (arity H)
      2*E d ≤ E (d+1)+J ∧ J ≤ C*(base H)^(-(10:ℝ))*π*(S T)^2 := by
  intro G N E
  have h (d : ℕ) (hd : d ≤ N) :=
    energy hc hw hD hπ hy (count_pos H d) (horizon H d T) (length_range hd T).1
      (length_range hd T).2
  refine ⟨(h 0 (Nat.zero_le _)).1,(h N le_rfl).2.1,?_⟩
  intro d hd J
  refine ⟨?_,apply_division hc hH hπ hu hy hr hw hW d hd⟩
  have he := (h d hd.le).2.2 _ _ (arity_pos H) (refine_length H d T)
  rw [← grid] at he
  exact he

end TetrominoDeposition.Sh.Link.Marked.Iterate
