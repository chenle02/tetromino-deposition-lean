/-
Le Chen. A strict excess at an arbitrary prefix is detected on a finite grid. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.SuffixGrid
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {s t A q : ℝ} {i y : ℤ} {F : Finset ℤ}

def prefixExcess (X : Diagram Ω) (t A : ℝ) (F : Finset ℤ) : Set Ω :=
  {ω | ∃ s ∈ Icc 0 t, ∃ i ∈ F, A < X.score 0 s 0 i ω - s*X.speed 0}

def prefixAt (X : Diagram Ω) (A : ℝ) (F : Finset ℤ) (s : ℝ) : Set Ω :=
  {ω | ∃ i ∈ F, A < X.score 0 s 0 i ω - s*X.speed 0}

lemma prefix_join (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hs : 0 ≤ s) (hst : s ≤ t) (hq : X.HasScore s (t-s) 0 i y ω q) :
    X.score 0 s 0 i ω + q ≤ X.score 0 t 0 y ω := by
  have h : X.HasScore (0+s) (t-s) 0 i y ω q := by rwa [zero_add]
  simpa only [add_sub_cancel] using h.prepend hn hd le_rfl hs (sub_nonneg.mpr hst)

/-- Extend a prefix by staying at its endpoint. The physical weight
cannot decrease during the extension. -/
lemma prefix_stay (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hs : 0 ≤ s) (hst : s ≤ t) (i : ℤ) :
    X.score 0 s 0 i ω - X.drift*(t-s) ≤ X.score 0 t 0 i ω := by
  have hh : (0 : WithBot ℤ) ≤ X.slabWeight s (t-s) i i ω :=
    passage_stay hn (X.slab s (t-s)).property
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe (0:ℤ)).trans_le hh))
  rw [← hk,← WithBot.coe_zero,WithBot.coe_le_coe] at hh
  have hp : X.HasScore s (t-s) 0 i i ω (X.d*k-X.drift*(t-s)) :=
    ⟨k,hk.symm,by rw [zero_mul,add_zero]⟩
  have he := prefix_join hn hd hs hst hp
  linarith only [he,mul_nonneg X.d_pos.le (by exact_mod_cast hh : (0:ℝ) ≤ k)]

lemma prefix_grid (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (he : ω ∈ X.prefixExcess t A F) :
    ∃ n, ∃ p ∈ suffixGrid t n, ω ∈ X.prefixAt A F p := by
  obtain ⟨s,hs,i,hi,hx⟩ := he
  rcases hs.2.eq_or_lt with h | h
  · subst s
    exact ⟨0,t,end_mem_suffixGrid _ _,i,hi,hx⟩
  let g := fun p : ℝ => X.score 0 s 0 i ω - X.drift*(p-s) - p*X.speed 0
  have hc : Continuous g := by unfold g; fun_prop
  have hv : {p | A < g p} ∈ 𝓝 s :=
    (isOpen_lt continuous_const hc).mem_nhds (by simpa [g] using hx)
  obtain ⟨b,hb,hsub⟩ := exists_Ico_subset_of_mem_nhds' hv h
  obtain ⟨r,h₁,h₂⟩ := exists_rat_btwn hb.1
  obtain ⟨n,hn'⟩ := rational_mem_suffixGrid (r := t) (t := r)
    ⟨hs.1.trans h₁.le,h₂.le.trans hb.2⟩
  have hr : A < g r := hsub ⟨h₁.le,h₂⟩
  exact ⟨n,r,hn',i,hi,hr.trans_le (sub_le_sub (prefix_stay hn hd hs.1 h₁.le i) le_rfl)⟩

end TetrominoDeposition.Ages.Diagram
