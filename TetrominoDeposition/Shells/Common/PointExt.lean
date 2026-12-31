/-
Le Chen. A properly ordered code is determined by its marked points. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.Points

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ Tag RecordZ)
open Graphical (Time)
open Insertion

variable {b : Band} {d e : Code}

private lemma point_next (hd : Proper b d) (h : ∀ t z, Holds d t z → Holds e t z)
    (i : ℕ) (hi : i < d.1) (hp : ∀ j < i, d.2 j = e.2 j) :
    i < e.1 ∧ ∃ k, i ≤ k ∧ k < e.1 ∧ e.2 k = d.2 i := by
  obtain ⟨k,hk,he⟩ := h (d.2 i).1 (d.2 i).2 ⟨i,hi,rfl⟩
  change e.2 k = d.2 i at he
  have hi' : i ≤ k := by
    by_contra hn₀
    have hn := lt_of_not_ge hn₀
    have hh := hd.2.1 k i hn hi
    rw [hp k hn,he] at hh
    exact (lt_irrefl _) hh
  exact ⟨hi'.trans_lt hk,k,hi',hk,he⟩

private lemma point_prefix (hd : Proper b d) (he : Proper b e)
    (h : ∀ t z, Holds d t z ↔ Holds e t z) (i : ℕ) :
    (i < d.1 ↔ i < e.1) ∧ d.2 i = e.2 i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hf := point_next hd (fun t z => (h t z).mp) i
    have hg := point_next he (fun t z => (h t z).mpr) i
    have hp (j) (hj : j < i) := (ih j hj).2
    have hq (j) (hj : j < i) := (hp j hj).symm
    have hi : i < d.1 ↔ i < e.1 := ⟨fun h => (hf h hp).1,fun h => (hg h hq).1⟩
    refine ⟨hi,?_⟩
    by_cases hd' : i < d.1
    · obtain ⟨he',k,hik,hk,hkd⟩ := hf hd' hp
      obtain ⟨_,j,hij,hj,hje⟩ := hg he' hq
      rcases hik.eq_or_lt with rfl|hik'
      · exact hkd.symm
      rcases hij.eq_or_lt with rfl|hij'
      · exact hje
      have ht := hd.2.1 i j hij' hj
      have ht' := he.2.1 i k hik' hk
      rw [hje] at ht
      rw [hkd] at ht'
      exact (ht.not_ge ht'.le).elim
    · exact (hd.2.2 i (le_of_not_gt hd')).trans
        (he.2.2 i (le_of_not_gt (mt hi.mpr hd'))).symm

lemma proper_ext (hd : Proper b d) (he : Proper b e)
    (h : ∀ t z, Holds d t z ↔ Holds e t z) : d = e := by
  have hp := point_prefix hd he h
  refine Prod.ext (le_antisymm ?_ ?_) (funext fun i => (hp i).2)
  · exact le_of_not_gt fun hlt => (lt_irrefl _) ((hp e.1).1.mp hlt)
  · exact le_of_not_gt fun hlt => (lt_irrefl _) ((hp d.1).1.mpr hlt)

end TetrominoDeposition.Shells.Common
