module

public import TetrominoDeposition.Cell.BinRead

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

lemma readRegion_eq {t : ℕ → Time} {A : Tag → Set Time}
    (h₀ : t 0 = 0) (ht : Monotone t) {x : ClockField}
    (hx : ∀ p, x p 0 = 0 ∧ Monotone (x p)) (idx : Time → ℕ)
    (o : Observation) (hs : t (idx o.2.1) = o.2.1) (hu : t (idx o.2.2) = o.2.2) :
    readRegion idx (fun z : bins t A => onGrid t x z.val) o = region A x o := by
  rcases o with ⟨p,s,u⟩
  change t (idx s) = s at hs
  change t (idx u) = u at hu
  simp only [readRegion,region]
  split
  · rename_i h
    have hsu : idx s ≤ idx u := by
      rcases h.1.eq_or_lt with he|hl
      · exact (congrArg idx he).le
      · exact le_of_not_gt fun he => hl.not_ge (by simpa only [hs,hu] using ht he.le)
    calc
      _ = ∑ k ∈ Finset.Ico (idx s) (idx u), increments t (x p) k := by
        refine Finset.sum_congr rfl fun k hk => readBin_eq ht x p ?_
        obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hk
        exact (Ioc_subset_Ioc (hs.ge.trans (ht hl))
          ((ht (Nat.succ_le_of_lt hr)).trans hu.le)).trans h.2
      _ = _ := by rw [sum_bins h₀ ht (hx p).1 (hx p).2 hsu,hs,hu]
  · rfl

/-- Use one schedule for all requested endpoints across all regions.
Indices of repeated times are chosen consistently. -/
lemma common_grid {I : Type} [Fintype I] (J : I → Finset Observation) :
    ∃ (t : ℕ → Time) (idx : Time → ℕ), t 0 = 0 ∧ Monotone t ∧
      ∀ i, ∀ o ∈ J i, t (idx o.2.1) = o.2.1 ∧ t (idx o.2.2) = o.2.2 := by
  classical
  let s := Finset.univ.biUnion J
  let u := s.image (fun o => o.2.1) ∪ s.image (fun o => o.2.2)
  obtain ⟨t,h₀,ht,hr⟩ := schedule u
  choose f hf using hr
  let idx := fun r => if h : r ∈ u then f ⟨r,h⟩ else 0
  have hi : ∀ r ∈ u, t (idx r) = r := by
    intro r h
    exact (congrArg t (dite_eq_left h)).trans (hf ⟨r,h⟩)
  refine ⟨t,idx,h₀,ht,?_⟩
  intro i o ho
  have h : o ∈ s := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ho⟩
  exact ⟨hi _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)),
    hi _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))⟩

end TetrominoDeposition.Cell
