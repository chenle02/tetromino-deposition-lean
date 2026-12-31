/-
Le Chen. A countable description of occupied sites in deterministic strips. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Selected.InspectPass
public import TetrominoDeposition.Shells.Diameter.MeshLayer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (meshLeft meshRight mesh_span mesh_faces Visible Probe probe probe_read
  probe_pair slab_on)

variable {m n : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ} {right : Bool}
  {T v a t L : ℝ} {X Y : AxisZ} {p q : History} {D : Fin n → Finset ℤ}

def Window (a L : ℝ) (j : ℕ) (c : Layer) : Prop :=
  IsLayer none c ∧ c ∈ Icc (meshLeft a L j) (meshRight a L j)

def Stops (a L : ℝ) (j : ℕ) (p : History) (i : ℤ) : Prop :=
  ∃ c, Window a L j c ∧ p.site c = i

def Trace (a L : ℝ) (D : Fin n → Finset ℤ) (p : History) : Prop :=
  ∀ j i, i ∈ D j ↔ Stops a L j p i

lemma trace_exists (p : History) (a L : ℝ) (n : ℕ) : ∃ D : Fin n → Finset ℤ, Trace a L D p := by
  classical
  let S := Finset.image (Cell.tracedSites p.word p.start) (Finset.range (p.steps.length+1))
  refine ⟨fun j => S.filter (Stops a L j p),fun j i => ?_⟩
  rw [Finset.mem_filter]
  refine and_iff_right_of_imp fun h => ?_
  obtain ⟨c,_,rfl⟩ := h
  exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr
    (Nat.lt_succ_of_le (List.takeWhile_prefix _ |>.length_le)),rfl⟩

lemma trace_unique (hp : slab 0 T X p) (hq : slab 0 T X q)
    (hsite : ∀ c, p.On none c → p.site c = q.site c)
    (hw : ∀ j : Fin n, Icc (meshLeft a L j) (meshRight a L j) ⊆
      Icc (before 0) (after (0+T)))
    {F : Fin n → Finset ℤ} (hd : Trace a L D p) (hf : Trace a L F q) : D = F := by
  ext j i
  rw [hd j i, hf j i]
  apply exists_congr
  intro c
  refine and_congr_right fun hc => ?_
  have hq' := (slab_on hq).mpr ⟨hc.1, hw j hc.2⟩
  rw [hsite c ((slab_on hp).mpr ((slab_on hq).mp hq'))]

lemma chosen_sites (hp : Chosen T site r right X p) (hq : Chosen T site r right X q)
    (c : Layer) (hc : p.On none c) : p.site c = q.site c := by
  have h := hp.2 q hq.1 c hc
  have k := hq.2 p hp.1 c
    ((slab_on (chosen_slab hq)).mpr ((slab_on (chosen_slab hp)).mp hc))
  cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h k
  · exact le_antisymm h k
  · exact le_antisymm k h

end TetrominoDeposition.Shells.Selected
