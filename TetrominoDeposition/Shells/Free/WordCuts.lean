/-
Le Chen. Two distinct deterministic cuts arbitrarily close to the original faces. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.Objects
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales)

variable {a s ε : ℝ} {c d : Layer}

private lemma word_left (hc : before a ≤ c) (hd : c ≤ after (a+s)) (he : 0 < ε) :
    ∃ l ∈ cuts a s, before l ≤ c ∧ time c - ε ≤ l ∧ (l < time c ∨ l = a) := by
  have h₁ : a ≤ time c := Prod.Lex.monotone_fst _ _ hc
  have h₂ : time c ≤ a+s := Prod.Lex.monotone_fst _ _ hd
  rcases lt_or_eq_of_le h₁ with h|h
  · obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (max_lt h (sub_lt_self _ he))
    obtain ⟨ha,hε⟩ := max_lt_iff.mp hr
    exact ⟨r,⟨⟨ha.le,hr'.le.trans h₂⟩,.inr (.inr ⟨r,rfl⟩)⟩,
      Prod.Lex.le_iff.mpr (.inl hr'),hε.le,.inl hr'⟩
  · exact ⟨a,⟨⟨le_rfl,h₁.trans h₂⟩,.inl rfl⟩,hc,by linarith,.inr rfl⟩

private lemma word_right (hc : before a ≤ d) (hd : d ≤ after (a+s)) (he : 0 < ε) :
    ∃ u ∈ cuts a s, d ≤ after u ∧ u ≤ time d + ε ∧ (time d < u ∨ u = a+s) := by
  have h₁ : a ≤ time d := Prod.Lex.monotone_fst _ _ hc
  have h₂ : time d ≤ a+s := Prod.Lex.monotone_fst _ _ hd
  rcases lt_or_eq_of_le h₂ with h|h
  · obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_min h (lt_add_of_pos_right _ he))
    obtain ⟨hb,hε⟩ := lt_min_iff.mp hr'
    exact ⟨r,⟨⟨h₁.trans hr.le,hb.le⟩,.inr (.inr ⟨r,rfl⟩)⟩,
      Prod.Lex.le_iff.mpr (.inl hr),hε.le,.inl hr⟩
  · exact ⟨a+s,⟨⟨h₁.trans h₂,le_rfl⟩,.inr (.inl rfl)⟩,hd,by linarith,.inr rfl⟩

lemma word_cuts (hs : 0 < s) (hc : before a ≤ c) (hcd : c ≤ d) (hd : d ≤ after (a+s))
    (he : 0 < ε) :
    ∃ l ∈ cuts a s, ∃ u ∈ cuts a s, l < u ∧ before l ≤ c ∧ d ≤ after u ∧
      u-l ≤ time d - time c + 2*ε := by
  obtain ⟨l,hl,hlc,hl',hl₀⟩ := word_left hc (hcd.trans hd) he
  obtain ⟨u,hu,hdu,hu',hu₀⟩ := word_right (hc.trans hcd) hd he
  refine ⟨l,hl,u,hu,?_,hlc,hdu,by linarith⟩
  have ht : time c ≤ time d := Prod.Lex.monotone_fst _ _ hcd
  have h₁ : l ≤ time c := Prod.Lex.monotone_fst _ _ hlc
  have h₂ : time d ≤ u := Prod.Lex.monotone_fst _ _ hdu
  rcases hl₀ with h|rfl
  · exact h.trans_le (ht.trans h₂)
  rcases hu₀ with h|rfl
  · exact (h₁.trans ht).trans_lt h
  exact lt_add_of_pos_right _ hs

end TetrominoDeposition.Shells.Free
