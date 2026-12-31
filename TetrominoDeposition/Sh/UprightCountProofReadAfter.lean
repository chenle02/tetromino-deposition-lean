/-
Le Chen. T:sh-order, I11d. P:sh-bar-count, A4. A measurable test for both paths and for
all competitive visitors. Adapted from Shells.Count.{ReadPair,ReadAfter}. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCountProofReadPrice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Counting

open Shells
open Cell (AxisZ Tag)
open Shells.Count (Face Rewards whole Narrow Early InBox Centre Packed Exterior Tests
  MeasurableFace MeasurableRewards tally Moment)

open Shells.Count (Visit fullPath earlySet earlySet_meas earlySet_iff visitSet visitSet_iff
  visitSet_meas narrowSet narrowSet_meas narrowSet_iff)

section
open Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid)
open Graphical (test_exists test_forall test_const test_imp)

variable {Y : Type*} {b : AxisZ × Y → Rewards} {N t a : ℝ}
  {A : Script → Set AxisZ} {P : AxisZ → History → Prop} {w : AxisZ × Y}

def pairSet (N t a : ℝ) (b : AxisZ × Y → Rewards) (A : Script → Set AxisZ) :
    Set (AxisZ × Y) :=
  {w | ∃ i : Bool → Script, w.1 ∈ earlySet N t (i false) (i true) ∧
    ∀ j, w ∈ closeScore N a b j (i j) ∧ w.1 ∈ A (i j)}

lemma pairSet_meas [MeasurableSpace Y] (hb : MeasurableRewards b)
    (N t a : ℝ) (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (pairSet N t a b A) :=
  test_exists fun i => ((earlySet_meas N t (i false) (i true)).preimage measurable_fst).inter
    (test_forall fun j => (closeScore_meas hb N a j (i j)).inter
      ((hA (i j)).preimage measurable_fst))

lemma close_valid {j : Bool} {i : Script} (h : w ∈ closeScore N a b j i) :
    w.1 ∈ readSet (before 0) (after N) i := h.1.1

lemma pairSet_iff (hx : RegularAxis w.1)
    (hA : ∀ i, w.1 ∈ readSet (before 0) (after N) i →
      (w.1 ∈ A i ↔ P w.1 (fullPath N i w.1))) :
    w ∈ pairSet N t a b A ↔ ∃ p : Bool → History, Early t (p false) (p true) ∧
      ∀ j, Near N w.1 (b w) j a (p j) ∧ P w.1 (p j) := by
  constructor
  · rintro ⟨i,he,hi⟩
    have h (j) := close_valid (hi j).1
    exact ⟨fun j => fullPath N (i j) w.1,(earlySet_iff hx (h false) (h true)).mp he,
      fun j => ⟨closeScore_contender hx (hi j).1,(hA _ (h j)).mp (hi j).2⟩⟩
  · rintro ⟨p,he,hp⟩
    have h (j) := contender_script (b := b) hx (hp j).1
    choose i hi hi' using h
    refine ⟨i,(earlySet_iff hx (close_valid (hi false)) (close_valid (hi true))).mpr ?_,
      fun j => ⟨hi j,(hA _ (close_valid (hi j))).mpr ?_⟩⟩
    · rwa [hi',hi']
    · rw [hi']
      exact (hp j).2
end
open Graphical (test_forall test_imp)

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
      ∀ j p, Near N w.1 (b w) j a p → Visit r W z p := by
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

end TetrominoDeposition.Sh.Upright.Counting
