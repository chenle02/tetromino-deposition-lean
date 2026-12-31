/- Le Chen. X1b. Finite time sums with two values at a cut. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.Merger
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

namespace Quiet

/-- Omit both endpoints. The first value is the one on the higher
physical-time side, the second on the lower side. -/
lemma sum_sides (high low : Time → ℝ) (l r : Time) (C : Finset Time) (hlr : l < r)
    (hc : ∀ u ∈ C, l < u ∧ u < r)
    (hs : ∀ s t, l ≤ s → s < t → t ≤ r →
      (∀ u ∈ C, ¬(s < u ∧ u < t)) → low t = high s) :
    low r - high l = ∑ u ∈ C, (high u - low u) := by
  induction C using Finset.induction_on_max generalizing r with
  | empty =>
    rw [Finset.sum_empty,hs l r le_rfl hlr le_rfl (by simp),sub_self]
  | insert u C hmax ih =>
    have hu := hc u (Finset.mem_insert_self u C)
    have hne : u ∉ C := fun h => (hmax u h).false
    have he : low r = high u := by
      apply hs u r hu.1.le hu.2 le_rfl
      intro v hv hv'
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact hv'.1.false
      exact (hmax v hv).not_ge hv'.1.le
    have hprev := ih u hu.1 (fun v hv =>
      ⟨(hc v (Finset.mem_insert_of_mem hv)).1,hmax v hv⟩)
      (fun s t h₁ h₂ h₃ hfree => hs s t h₁ h₂ (h₃.trans hu.2.le) (by
        intro v hv hv'
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact hv'.2.not_ge h₃
        exact hfree v hv hv'))
    rw [Finset.sum_insert hne,← hprev,he]
    ring

/-- A finite set of sites has only finitely many rings up to T. -/
lemma finite_times {n : Counts} (hn : good n) (T : Time) {J : Set ℤ} (hJ : J.Finite) :
    {v : Time | v ≤ T ∧ ∃ i ∈ J, ring n i v}.Finite := by
  have h : (⋃ i ∈ J, {v : Time | v ≤ T ∧ ring n i v}).Finite :=
    hJ.biUnion fun i _ => (hn.1 i).2.2.2.1 T
  exact h.subset fun v ⟨ht,i,hi,hr⟩ => mem_biUnion hi ⟨ht,hr⟩

/-- Reindex a signed sum by physical time when the clock is simple.
The finite sets may include any number of zero contributions. -/
lemma sum_rings {n : Counts} (hn : good n) (T : Time) (f : Time → ℝ)
    (J : Finset ℤ) (C : Finset Time)
    (hc : ∀ t ∈ C, t ≤ T ∧ ∃ i ∈ J, ring n i t)
    (hf : ∀ i t, t ≤ T → ring n i t → f t ≠ 0 → i ∈ J ∧ t ∈ C) :
    (∑' i : ℤ, ∑' t : {t : Time // t ≤ T ∧ ring n i t}, f t) = ∑ t ∈ C, f t := by
  have hi (i : ℤ) : (∑' t : {t : Time // t ≤ T ∧ ring n i t}, f t) =
      ∑ t ∈ C, if t ≤ T ∧ ring n i t then f t else 0 := by
    rw [tsum_eq_sum (s := C.subtype (fun t => t ≤ T ∧ ring n i t))]
    · rw [Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
    intro t ht
    by_contra h
    exact ht (Finset.mem_subtype.mpr (hf i _ t.2.1 t.2.2 h).2)
  rw [tsum_eq_sum (s := J)]
  · simp_rw [hi]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨ht',i,hj,hr⟩ := hc t ht
    rw [Finset.sum_eq_single_of_mem i hj,ite_eq_left ⟨ht',hr⟩]
    exact fun j _ hji => ite_eq_right fun h => hji (ring_unique hn h.2 hr)
  intro i h
  refine (tsum_congr (g := fun _ => 0) ?_).trans tsum_zero
  intro t
  by_contra hne
  exact h (hf i _ t.2.1 t.2.2 hne).1

end Quiet

end TetrominoDeposition.Sh.Vacancy
