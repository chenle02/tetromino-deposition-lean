/-
Le Chen. An exact reader for the post-insertion test. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ReadPair

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid)
open Graphical (test_exists test_forall test_const test_imp)

variable {Y : Type*} {b : AxisZ × Y → Rewards} {w : AxisZ × Y} {N t a r W C : ℝ}
  {z : Centre}

private lemma pair_true (hx : RegularAxis w.1) :
    w ∈ pairSet N t a b (fun _ => univ) ↔ DisjointAt N a t w.1 (b w) := by
  rw [pairSet_iff (P := fun _ _ => True) hx (fun _ _ => iff_true_intro trivial)]
  simp only [and_true,DisjointAt]

def visits (N a r W : ℝ) (z : Centre) (b : AxisZ × Y → Rewards) : Set (AxisZ × Y) :=
  {w | ∀ j i, w ∈ closeScore N a b j i → w.1 ∈ visitSet N r W z i}

lemma visits_iff (hx : RegularAxis w.1) :
    w ∈ visits N a r W z b ↔
      ∀ j p, Contender (whole N w.1) (price (b w) j) a p → Visit r W z p := by
  constructor
  · intro h j p hp
    obtain ⟨i,hi,rfl⟩ := contender_script (b := b) hx hp
    exact (visitSet_iff hx (close_valid hi)).mp (h j i hi)
  · intro h j i hi
    exact (visitSet_iff hx (close_valid hi)).mpr (h j _ (closeScore_contender hx hi))

lemma reads_after [MeasurableSpace Y] (hb : MeasurableRewards b) (N r B W C : ℝ) :
    ∃ F : Centre → Set (AxisZ × Y), ∀ z, MeasurableSet (F z) ∧ ∀ w, RegularAxis w.1 →
      (w ∈ F z ↔ AfterTest N r B W C z w.1 (b w)) := by
  let h := 8*(C*B)
  refine ⟨fun z =>
    pairSet N (z.1-2*r) h b (narrowSet N r W C z) ∩
    (pairSet N (z.1+r) h b (fun _ => univ))ᶜ ∩ visits N h r W z b,fun z => ⟨?_,?_⟩⟩
  · refine ((pairSet_meas hb _ _ _ (narrowSet_meas N r W C z)).inter
      (pairSet_meas hb _ _ _ (fun _ => MeasurableSet.univ)).compl).inter ?_
    exact test_forall fun j => test_forall fun i => test_imp (closeScore_meas hb N h j i)
      ((visitSet_meas N r W z i).preimage measurable_fst)
  intro w hx
  rw [mem_inter_iff,mem_inter_iff,mem_compl_iff,and_assoc,pair_true hx,visits_iff hx]
  exact and_congr_left fun _ => pairSet_iff (P := fun _ => Narrow r W C z) hx
    (fun _ hi => narrowSet_iff hx hi)

end TetrominoDeposition.Shells.Count
