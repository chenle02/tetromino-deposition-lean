/-
Le Chen. A disjoint list of strips changes the source exactly once off the trace. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PatchEdge
public import TetrominoDeposition.Shells.Selected.TraceMask

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Selected

open Graphical (Time)

variable {n : ℕ} {a L : ℝ}

def patchSlots (a L : ℝ) (D : Fin n → Finset ℤ) : List (Fin n) → List PatchCut
  | [] => []
  | j :: js => patchEdge a L (D j) j.val :: patchEdge a L (D j) (j.val+1) ::
      patchSlots a L D js

def bandCuts (a L : ℝ) (D : Fin n → Finset ℤ) :=
  patchSlots a L D (List.finRange n)

lemma patch_strip_unique (hL : 0 ≤ L) {t : ℝ} {j k : Fin n}
    (hj : t ∈ Ioc (a+(j.val:ℝ)*L) (a+((j.val+1:ℕ):ℝ)*L))
    (hk : t ∈ Ioc (a+(k.val:ℝ)*L) (a+((k.val+1:ℕ):ℝ)*L)) : j = k := by
  apply Fin.ext
  rcases lt_trichotomy j.val k.val with h|h|h
  · exact (hk.1.not_ge (hj.2.trans (patch_time_mono a hL (Nat.succ_le_of_lt h)))).elim
  · exact h
  exact (hj.1.not_ge (hk.2.trans (patch_time_mono a hL (Nat.succ_le_of_lt h)))).elim

lemma slots_flip (ha : 0 ≤ a) (hL : 0 ≤ L) (D : Fin n → Finset ℤ) (t : Time)
    (i : ℤ) (js : List (Fin n)) (hd : js.Nodup) :
    patchFlip t i (patchSlots a L D js) ↔
    ∃ j ∈ js, (t:ℝ) ∈ Ioc (a+(j.val:ℝ)*L) (a+((j.val+1:ℕ):ℝ)*L) ∧ i ∉ D j := by
  induction js with
  | nil => simp [patchSlots,patchFlip]
  | cons j js ih =>
    obtain ⟨hj,hjs⟩ := List.nodup_cons.mp hd
    rw [patchSlots,patch_step ha hL]
    split
    · rename_i h
      refine ⟨fun _ => ⟨j,List.mem_cons_self,h⟩,fun _ hh => ?_⟩
      obtain ⟨k,hk,hk',_⟩ := (ih hjs).mp hh
      exact hj ((patch_strip_unique hL hk' h.1) ▸ hk)
    rename_i h
    rw [ih hjs]
    refine ⟨?_,?_⟩
    · rintro ⟨k,hk,hk'⟩
      exact ⟨k,List.mem_cons_of_mem _ hk,hk'⟩
    rintro ⟨k,hk,hk'⟩
    rcases List.mem_cons.mp hk with rfl|hk
    · exact (h hk').elim
    exact ⟨k,hk,hk'⟩

lemma band_flip (ha : 0 ≤ a) (hL : 0 ≤ L) (D : Fin n → Finset ℤ) (t : Time) (i : ℤ) :
    patchFlip t i (bandCuts a L D) ↔ OffTrace a L D (t:ℝ) i := by
  rw [bandCuts,slots_flip ha hL D t i _ (List.nodup_finRange n)]
  simp only [List.mem_finRange,true_and,OffTrace]

end TetrominoDeposition.Shells.Selected
