/-
Le Chen. Reading a prescribed trace on the regular records. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Trace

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

def ProbeStops (a L : ℝ) (j : ℕ) (X : AxisZ) (p : History) (i : ℤ) : Prop :=
  ∃ k : Probe, let c := probe (meshLeft a L j) (meshRight a L j) k X
    Window a L j c ∧ p.site c = i

lemma probe_stops_iff (hX : RegularAxis X) (hp : p.Valid X none) (i : ℤ) (j : ℕ) :
    ProbeStops a L j X p i ↔ Stops a L j p i := by
  constructor
  · exact fun ⟨_,h⟩ => ⟨_,h⟩
  · rintro ⟨c,⟨_,hl,hr⟩,rfl⟩
    obtain ⟨k,hk,h₁,h₂,hs,_⟩ := probe_pair hX hp hp (.inl rfl) hl (meshRight a L j)
    exact ⟨k,⟨hk,h₁,h₂.trans hr⟩,hs⟩

lemma inspect_stops {p : AxisZ → History} (hp : Diameter.Observed id p) (i : ℤ) (j : ℕ) :
    Visible id (fun X => ProbeStops a L j X (p X) i) := by
  refine Visible.ex fun k => ?_
  have hc := probe_read (meshLeft a L j) (meshRight a L j) k
  exact Visible.and (Visible.of_meas (hc.ordinary.inter (hc.inside _ _)))
    (Visible.of_meas (measurableSet_eq_fun (hp.site _ hc) measurable_const))

def Draw (T a L : ℝ) (site : Fin m → ℤ) (r : Fin m → ℝ) (right : Bool)
    (D : Fin n → Finset ℤ) (X : AxisZ) : Prop :=
  ∃ p, Chosen T site r right X p ∧ Trace a L D p

lemma draw_reads (D : Fin n → Finset ℤ) (T a L : ℝ) (site : Fin m → ℤ) (r : Fin m → ℝ)
    (right : Bool) : ∃ E, Reads (Draw T a L site r right D) E := by
  have H : Visible id (fun X => ∃ p, Chosen T site r right X p ∧
      ∀ j i, i ∈ D j ↔ ProbeStops a L j X p i) := by
    refine inspect_chosen fun p hp => Visible.all fun j => Visible.all fun i => ?_
    have h := inspect_stops (a := a) (L := L) hp i j
    have k : Visible id (fun _ => i ∈ D j) := Visible.const _
    exact ((k.imp h).and (h.imp k)).congr fun _ _ => iff_def.symm
  refine H.congr fun X hX => exists_congr fun p => and_congr_right fun hp => ?_
  exact forall_congr' fun j => forall_congr' fun i =>
    iff_congr Iff.rfl (probe_stops_iff hX (chosen_slab hp).1 i j)

end TetrominoDeposition.Shells.Selected
