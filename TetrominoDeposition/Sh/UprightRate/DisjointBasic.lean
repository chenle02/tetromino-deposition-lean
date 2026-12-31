/-
Le Chen. I5, Chapter 20. Port of SQ1 Q6f, Chapter 20. Adapted from
Cell.PowerDisjointBasic and Cell.DropLetters.
-/
module

public import TetrominoDeposition.Sh.UprightRate.Base
public import TetrominoDeposition.Sh.UprightConnection.Paths
public import TetrominoDeposition.Sh.UprightSpatial.LocalTail
public import TetrominoDeposition.Sh.Tests.DisjointBasic
public import TetrominoDeposition.Cell.PowerDisjointClosure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Gain

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

open Cell
open Shells CuttingPlanarity BarTest
open Anchor (pre post axis Span span_pre used step_info)
open Function
open scoped Classical

namespace BK

open Cell.Competition Cell.DisjCert

/-- The auxiliary marks in grid replay serve only to identify launches.
The score always uses the full bar rule. -/
def PaidCert (n : Counts) (_b : Bits) (y : ℤ) (s t : Time) (z : ℝ) (S : Finset Key) : Prop :=
  (∀ k ∈ S, ObsIn n s t k) ∧
  ∃ L : List Key, (∀ k, k ∈ L ↔ k ∈ S) ∧
    L.Pairwise (fun a b => stamp n t b < stamp n t a) ∧
    z ≤ (Competition.letters full L).foldr paidRow (initialLine 0) y

def PaidScore (n : Counts) (_b : Bits) (s t : Time) (y : ℤ) := straight n s t 0 y

lemma paid_stay (z : Letter) (h : Profile ℝ) : h ≤ paidRow z h := by
  intro i
  unfold paidRow
  split
  next he =>
    subst i
    rw [step_cell,add_zero]
    split
    · exact (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
    · exact le_add_of_nonneg_right zero_le_one
  next => exact le_rfl

lemma paid_mono (z : Letter) : Monotone (paidRow z) := by
  intro g h hgh i
  unfold paidRow
  split
  next =>
    rw [step_cell,step_cell]
    split
    · exact max_le_max (add_le_add_left (hgh _) _) (max_le_max
        (add_le_add_left (hgh _) _) (add_le_add_left (hgh _) _))
    · exact add_le_add_left (hgh _) _
  next => exact hgh i

lemma paid_sub {l r : List Letter} (g : l.Sublist r) (h : Profile ℝ) :
    l.foldr paidRow h ≤ r.foldr paidRow h := by
  induction g with
  | slnil => exact le_rfl
  | cons z _ ih => exact ih.trans (paid_stay z _)
  | cons_cons z _ ih => exact paid_mono z ih

lemma cert_paid {n : Counts} (hn : good n) {s t : Time} (hst : s ≤ t)
    {b : Bits} {y : ℤ} {z : ℝ} {S : Finset Key} (h : PaidCert n b y s t z S) :
    z ≤ PaidScore n b s t y := by
  obtain ⟨hO,L,hL,hp,hz⟩ := h
  obtain ⟨k,hk⟩ := hn.2 s t hst y
  let Λ := S.image Prod.fst ∪ Finset.Icc (y - 4*((k+1:ℕ):ℤ)) (y + 4*((k+1:ℕ):ℤ))
  obtain ⟨J,hJ,_⟩ := schedule_exists hn.1 s t Λ
  have sub : L.Sublist J := sublist_of_pairwise hp hJ.2 fun j hj =>
    (hJ.1 j).mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((hL j).mp hj)),
      hO j ((hL j).mp hj)⟩
  rw [PaidScore,straight,zero_mul,sub_zero,paid_word hn hst hJ (Finset.subset_union_right) hk]
  exact hz.trans (paid_sub (sub.map _) _ y)

end BK

end TetrominoDeposition.Sh.Upright.Gain
