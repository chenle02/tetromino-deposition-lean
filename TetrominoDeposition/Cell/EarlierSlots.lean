/-
Le Chen. Chronological decisions in a finite box of candidate launches. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.FillTrials

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J A D : List Slot} {z : Slot} {i : ℤ} {Λ : Finset ℤ}
  {x : TrialField} {δ : unitInterval}

lemma chronology.earlier (h : chronology Λ r T n J) (hn : good n)
    (hJ : J = A ++ z :: D) (hv : v < stamp (candidates n) T z)
    (hr : ring (candidates n) i v) (hi : slotAt (candidates n) i v ∈ J) :
    slotAt (candidates n) i v ∈ A := by
  have ht := (arrival_of_ring (candidates_good hn).1 hr
    (hv.le.trans (arrival_horizon _ _ _ _))).2
  let w := slotAt (candidates n) i v
  have he : stamp (candidates n) T w = v := ht
  rw [hJ,List.mem_append,List.mem_cons] at hi
  rcases hi with ha|hz|hd
  · exact ha
  · have : w = z := hz
    rw [this] at he
    exact (hv.ne he.symm).elim
  · have hp := h.2
    rw [hJ,List.pairwise_append,List.pairwise_cons] at hp
    exact (hv.not_ge (he ▸ (hp.2.1.1 w hd).le)).elim

lemma chronology.mask (h : chronology Λ r T n J) (hn : good n)
    (hJ : J = A ++ z :: D) (hout : ∀ i, i ∉ J → L i = K i) :
    earlierMask n (stamp (candidates n) T z)
      (writeMask J K (A.map L)) L := by
  intro i v hv hr
  by_cases hi : slotAt (candidates n) i v ∈ J
  · have ha := h.earlier hn hJ hv hr hi
    have hd := h.distinct
    rw [hJ,List.nodup_append] at hd
    rw [hJ,write_prefix]
    exact read_after_write hd.1 _ _ ha
  exact (write_out hi K _).trans (hout _ hi).symm

lemma chronology.rule (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (hJ : J = A ++ z :: D) (hout : ∀ i, i ∉ J → L i = K i) (u : ℝ) :
    slotRule u r T p J K z (A.map L).reverse = slotEligible u r T p L z := by
  have hz : z ∈ J := by simp [hJ]
  rw [slotRule,List.reverse_reverse]
  exact pretest_mask hp (h.mask hp hJ hout) (h.time hp hz).2.1.1 u r z.1

end TetrominoDeposition.Cell
