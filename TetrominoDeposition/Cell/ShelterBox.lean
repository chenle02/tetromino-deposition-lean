/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.NoQuietPair

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {n : Counts} {s t T : Time} {j : ℤ} {r k : ℕ}

def largeBlock (j : ℤ) (k : ℕ) := Finset.Icc (j-2*k : ℤ) (j+2*k)

lemma large_card (j : ℤ) (k : ℕ) : (largeBlock j k).card = 4*k+1 := by
  rw [largeBlock,Int.card_Icc]
  omega

lemma quiet_sites (hn : regular n) (hst : s ≤ t) {side : Bool} (i : ℕ)
    (h : pairLoad n s t j side i = 0) :
    ∀ e, n (sideSite j side i e) t = n (sideSite j side i e) s := by
  rw [pair_load] at h
  intro e
  have he := (hn (sideSite j side i e)).2.1 hst
  cases e <;> omega

lemma shelter_box (hn : regular n) (hst : s ≤ t) {p q : ℕ}
    (hp : p < k) (hq : q < k)
    (h₁ : pairLoad n s t j false p = 0) (h₂ : pairLoad n s t j true q = 0)
    (hl : loadOn n s t (largeBlock j k) ≤ 20*k) :
    sheltered n s t j (20*k) := by
  have left := quiet_sites hn hst p h₁
  have right := quiet_sites hn hst q h₂
  refine ⟨j-2*p,j+2*q,by omega,by omega,?_,?_,?_,?_,?_⟩
  · simpa [sideSite,sub_add_eq_sub_sub] using left true
  · simpa [sideSite,sub_add_eq_sub_sub] using left false
  · simpa [sideSite,add_assoc] using right false
  · simpa [sideSite,add_assoc] using right true
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)) hl
    intro z hz
    simp only [largeBlock,Finset.mem_Icc] at hz ⊢
    omega

omit [MeasurableSpace Ω] in
lemma pair_exists (N : Ω → Counts) (s t : Time) (j : ℤ) (side : Bool) {ω : Ω}
    (g : ω ∉ noQuiet N s t j side k) :
    ∃ i < k, pairLoad (N ω) s t j side i = 0 := by
  by_contra! h
  exact g (Set.mem_iInter₂.mpr fun i hi => h i (Finset.mem_range.mp hi))

end Competition

end TetrominoDeposition.Cell
