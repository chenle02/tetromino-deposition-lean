/-
Le Chen. Integer rewards allow exact weak bounds from one-sided rational approximations.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Test
public import TetrominoDeposition.Shells.Free.Objects

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Free (cuts)

private lemma reward_gap {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    ∃ a b, x ∈ Ioo a b ∧ ∀ t ∈ Ioo a b, ∀ k : ℤ, f t ≤ k → f x ≤ k := by
  let j : ℤ := ⌈f x⌉ - 1
  have h : (j : ℝ) < f x := Int.lt_ceil.mp (by unfold j; omega)
  have hu := (isOpen_lt (continuous_const (y := (j:ℝ))) hf).mem_nhds h
  obtain ⟨a,b,hx,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  refine ⟨a,b,hx,fun t ht k hk => Int.ceil_le.mp ?_⟩
  have hl : (j : ℝ) < f t := hab ht
  have hn : j < k := by exact_mod_cast hl.trans_le hk
  unfold j at hn
  omega

variable {s r : ℝ} {c : Layer} {f : ℝ → ℝ}

lemma dense_before (hc : time c ∈ Icc s (s+r)) (hf : Continuous f) :
    ∃ t ∈ cuts s r, before t ≤ c ∧ ∀ k : ℤ, f t ≤ k → f (time c) ≤ k := by
  obtain ⟨a,b,h,hu⟩ := reward_gap hf (time c)
  rcases hc.1.eq_or_lt with he|hl
  · exact ⟨_,⟨hc,.inl he.symm⟩,Prod.Lex.le_iff.mpr (.inr ⟨rfl,Fin.zero_le _⟩),
      fun _ hk => hk⟩
  obtain ⟨q,hq,ht⟩ := exists_rat_btwn (max_lt hl h.1)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hq
  exact ⟨q,⟨⟨h₁.le,ht.le.trans hc.2⟩,.inr (.inr ⟨q,rfl⟩)⟩,
    Prod.Lex.le_iff.mpr (.inl ht),hu _ ⟨h₂,ht.trans h.2⟩⟩

lemma dense_after (hc : time c ∈ Icc s (s+r)) (hf : Continuous f) :
    ∃ t ∈ cuts s r, c ≤ after t ∧ ∀ k : ℤ, f t ≤ k → f (time c) ≤ k := by
  obtain ⟨a,b,h,hu⟩ := reward_gap hf (time c)
  rcases hc.2.eq_or_lt with he|hl
  · exact ⟨_,⟨hc,.inr (.inl he)⟩,Prod.Lex.le_iff.mpr (.inr ⟨rfl,Fin.le_last _⟩),
      fun _ hk => hk⟩
  obtain ⟨q,ht,hq⟩ := exists_rat_btwn (lt_min hl h.2)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hq
  exact ⟨q,⟨⟨hc.1.trans ht.le,h₁.le⟩,.inr (.inr ⟨q,rfl⟩)⟩,
    Prod.Lex.le_iff.mpr (.inl ht),hu _ ⟨h.1.trans ht,h₂⟩⟩

end TetrominoDeposition.Shells.Count
