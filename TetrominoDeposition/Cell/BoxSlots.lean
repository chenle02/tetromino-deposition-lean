/-
Le Chen. Chronological decisions in a finite box of candidate launches. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.ChronologyTarget
public import TetrominoDeposition.Cell.EligibilityClosure
public import Mathlib.Data.List.Sort

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J A D : List Slot} {z : Slot} {Λ : Finset ℤ}
  {x : TrialField} {δ : unitInterval}

lemma chronology.distinct (h : chronology Λ r T n J) : J.Nodup :=
  h.2.imp fun he h => by subst_vars; exact lt_irrefl _ he

lemma chronology.time (h : chronology Λ r T n J) (hn : good n) (hz : z ∈ J) :
    let v := stamp (candidates n) T z
    v ∈ Ioc r T ∧ ring (candidates n) z.1 v ∧ slotAt (candidates n) z.1 v = z := by
  obtain ⟨_,ha,hb⟩ := (h.1 z).mp hz
  have hm := (candidates_good hn).1
  obtain ⟨hr,he⟩ := arrival_spec hm hb
  exact ⟨⟨before_arrival hm hb ha,arrival_horizon _ _ _ _⟩,hr,
    Prod.ext rfl he⟩

def slotSet (Λ : Finset ℤ) (r T : Time) (n : Counts) : Finset Slot :=
  Λ.biUnion fun i =>
    (Finset.Ico (candidates n i r) (candidates n i T)).image (Prod.mk i)

lemma mem_slotSet :
    z ∈ slotSet Λ r T n ↔ inBox Λ r T n z := by
  rcases z with ⟨i,k⟩
  simp [slotSet,inBox]

lemma time_lt_unique {J D : List Slot} (f : Slot → Time)
    (h : J.Pairwise fun i j => f i < f j) (g : D.Pairwise fun i j => f i < f j)
    (he : ∀ z, z ∈ J ↔ z ∈ D) : J = D := by
  let R := fun i j => f i < f j
  have : Std.Irrefl R := ⟨fun i => lt_irrefl (f i)⟩
  have : Std.Antisymm R := ⟨fun _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim⟩
  exact h.eq_of_mem_iff g he

lemma chronology.unique (h : chronology Λ r T n J) (g : chronology Λ r T n D) : J = D :=
  time_lt_unique _ h.2 g.2 fun z => (h.1 z).trans (g.1 z).symm

end TetrominoDeposition.Cell
