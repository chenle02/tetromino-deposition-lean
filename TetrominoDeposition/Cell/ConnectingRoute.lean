/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.StepOpportunity
public import TetrominoDeposition.Cell.AnchorScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {s t a : Time} {x y z i : ℤ} {g : Mark}
  {u v δ : ℝ} {side : EndFixed} {m : ℕ}

lemma passage_join_nonneg (hn : good n) (has : a ≤ s) (hst : s ≤ t)
    (h₁ : 0 ≤ passage n b a s x z) (h₂ : 0 ≤ passage n b s t z y) :
    0 ≤ passage n b a t x y := by
  exact (add_nonneg h₁ h₂).trans (join_bound hn has hst)

lemma offer_route (hn : good n) (hf : fires n b i s g)
    (h : offers g (y-i) (x-i)) :
    0 ≤ passage n b 0 s x y := by
  obtain ⟨hit,read,hw⟩ := h
  obtain ⟨cs,q,hq,hpos⟩ := self_route (left_answer reads_raise hn b 0 hf.1.1 x)
  have r : Route n b 0 y (Ioc 0 s) ((x-i)::cs) x (weight g (y-i) (x-i) + q) :=
    .step ⟨hf.1.1,le_rfl⟩ hf hit (fun _ hv _ => hv.2) read (by simpa using hq)
  rw [← WithBot.coe_zero]
  exact (WithBot.coe_le_coe.mpr (add_nonneg hw hpos)).trans (best_weight hn bot_le ⟨_,r⟩)

lemma first_offer (hn : good n) (hc : n i 1 = 1) (hb : b (i,0) = g)
    (h : offers g (y-i) (x-i)) :
    0 ≤ passage n b 0 1 x y := by
  have hp : 0 < n i 1 := hc ▸ by decide
  have hle := arrival_horizon n i 1 0
  have hf := (fires_iff_index hn.1 b hle g).mpr ⟨0,hp,rfl,hb⟩
  exact passage_join_nonneg hn bot_le hle (offer_route hn hf h) (passage_stay hn hle)

end TetrominoDeposition.Cell
