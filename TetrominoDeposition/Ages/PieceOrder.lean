/-
Le Chen. Ordered passage values on the last slab. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.CommonVariation
public import TetrominoDeposition.Ages.SlabSuffix
public import TetrominoDeposition.Ages.RecordExchangeScore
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

open Cell

variable {ω : Ω} {u z T p q : ℝ} {x y i j : ℤ}

private lemma swap_slab (h : Exchange.ExchangeStarts)
    {n : Counts} {b : Marks} {s t : Time} {x y i j p q : ℤ}
    (hn : good n) (hst : s ≤ t) (hxy : x < y) (hji : j ≤ i)
    (hp : passage n b s t i x = ↑p) (hq : passage n b s t j y = ↑q) :
    ∃ k m : ℤ, passage n b s t j x = ↑k ∧ passage n b s t i y = ↑m ∧ p+q ≤ k+m := by
  obtain ⟨cs,hcs⟩ := ((passage_coe hn hst).mp hp).1
  obtain ⟨ds,hds⟩ := ((passage_coe hn hst).mp hq).1
  obtain ⟨es,fs,a,d,he,hf,ha⟩ := h n b hn.1 s t hst x y hxy cs ds i j p q hcs hds hji
  have h₁ := best_weight (b := b) (x := j) (y := x) (q := a) hn hst ⟨es,he⟩
  have h₂ := best_weight (b := b) (x := i) (y := y) (q := d) hn hst ⟨fs,hf⟩
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le h₁))
  obtain ⟨m,hm⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le h₂))
  rw [← hk,WithBot.coe_le_coe] at h₁
  rw [← hm,WithBot.coe_le_coe] at h₂
  exact ⟨k,m,hk.symm,hm.symm,ha.symm.le.trans (add_le_add h₁ h₂)⟩

/-- After exchanging, optimization at the new endpoints can only help. -/
lemma exchange_slab (h : LineInput.{v}) (hn : good (X.N ω)) (hxy : x < y)
    (hji : j ≤ i) (hp : X.HasScore z T u i x ω p) (hq : X.HasScore z T u j y ω q) :
    ∃ a b, X.HasScore z T u j x ω a ∧ X.HasScore z T u i y ω b ∧ p+q ≤ a+b := by
  obtain ⟨k,hk,rfl⟩ := hp
  obtain ⟨m,hm,rfl⟩ := hq
  obtain ⟨a,b,ha,hb,hab⟩ := swap_slab h.2.1 hn (X.slab z T).property hxy hji hk hm
  refine ⟨_,_,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,?_⟩
  have hle : (k : ℝ)+m ≤ (a : ℝ)+b := by exact_mod_cast hab
  linarith only [mul_le_mul_of_nonneg_left hle X.d_pos.le]

def pieceKernel (X : Diagram Ω) (z T u : ℝ) (ω : Ω) (i : ℤ) (y : ℕ) (p : ℝ) :=
  X.HasScore z T u i y ω p

lemma piece_ordered (h : LineInput.{v}) (hn : good (X.N ω)) (z T u : ℝ) :
    OrderedKernel (X.pieceKernel z T u ω) where
  unique ha hb := HasScore.unique ha hb
  exchange hij hyx ha hb := exchange_slab h hn (Int.ofNat_lt.mpr hij) hyx ha hb

end Diagram

end TetrominoDeposition.Ages
