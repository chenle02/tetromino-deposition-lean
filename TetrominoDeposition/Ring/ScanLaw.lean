/-
Le Chen. Separating the first tested rank from a finite list of later tests. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.SearchTarget
public import Mathlib.Data.Finset.Max

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → ℕ → ZMod L}

def restrictRanks (w : List ℕ) (z : ℕ → ZMod L) := fun i : w.toFinset => z i.val

def readRanks (w : List ℕ) (z : w.toFinset → ZMod L) :=
  w.map (fun i => if h : i ∈ w.toFinset then z ⟨i,h⟩ else 0)

omit [NeZero L] in
lemma read_restrict (w : List ℕ) (z : ℕ → ZMod L) :
    readRanks w (restrictRanks w z) = w.map z := by
  apply List.map_congr_left
  intro i hi
  simp only [dite_eq_left (List.mem_toFinset.mpr hi),restrictRanks]

lemma scan_meas {E : Type*} [MeasurableSpace E] (w : List ℕ) (f : List (ZMod L) → E) :
    Measurable (fun z : ℕ → ZMod L => f (w.map z)) := by
  have hm : Measurable (restrictRanks (L := L) w) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  simpa only [comp_def,read_restrict] using
    (measurable_of_countable (f ∘ readRanks w)).comp hm

lemma rank_mass (h : IID P (uniformOn univ) X) (i : ℕ) (a : ZMod L) :
    P.real {ω | X ω i = a} = 1 / (L : ℝ) := by
  rw [(h.2.2 i).measureReal_eq (p := fun x => x = a) (measurableSet_singleton a)]
  change (uniformOn (univ : Set (ZMod L))).real {a} = _
  rw [measureReal_def,uniformOn_univ,Measure.count_singleton,ZMod.card,
    ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_natCast]

/-- The remaining ranks may be scanned in any fixed order. A repeated
site value at two distinct ranks causes no loss of independence. -/
lemma scan_split (h : IID P (uniformOn univ) X) {i : ℕ} {w : List ℕ} (hi : i ∉ w)
    (a : ZMod L) (E : List (ZMod L) → Prop) :
    P.real {ω | X ω i = a ∧ E (w.map (X ω))} =
      (1 / (L : ℝ)) * P.real {ω | E (w.map (X ω))} := by
  let s : Finset ℕ := {i}
  let F := fun z : s → ZMod L => z ⟨i,by simp [s]⟩
  let D := {z : w.toFinset → ZMod L | E (readRanks w z)}
  have hd : Disjoint s w.toFinset := by simp [s,hi]
  have hh : IndepFun (fun ω => X ω i) (fun ω => restrictRanks w (X ω)) P :=
    (h.2.1.indepFun_finset s w.toFinset hd (fun _ => h.1.eval)).comp
      (measurable_of_countable F) measurable_id
  have he := hh.measure_inter_preimage_eq_mul {a} D (measurableSet_singleton a)
    (Set.to_countable D).measurableSet
  have ef : (fun ω => restrictRanks w (X ω)) ⁻¹' D = {ω | E (w.map (X ω))} := by
    ext ω
    simp only [mem_preimage,D,mem_ofPred_eq,read_restrict]
  rw [ef] at he
  rw [← rank_mass h i a]
  exact (congrArg ENNReal.toReal he).trans ENNReal.toReal_mul

end TetrominoDeposition.Ring
