/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.LineValue
public import TetrominoDeposition.Cell.VisitSlots

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D p : ParentHistory} {n : Counts} {C : Parents}
  {u : ℝ} {r v t T : Time} {w : Set Time} {y i j : ℤ} {z : Slot} {l m : List Slot}

variable {A : ParentHistory} {s a b : Time} {e d : Bool} {c : ℤ}

open scoped Topology

lemma line_quiet (hp : good p.1.1) (u : ℝ) (hst : s ≤ t)
    (hq : ∀ v ∈ Ioc s t, ¬ring p.1.1 i v) :
    lineValue u p s i = lineValue u p t i :=
  flow_quiet reads_real hp 0 (initialLine u) hst fun v hv h => hq v hv (cover_iff.mp h)

lemma line_before (hp : good p.1.1) (u : ℝ) (hst : s < t)
    (hq : ∀ v ∈ Ioo s t, ¬ring p.1.1 i v) :
    lineValue u p s i = priorValue u p t i := by
  have := nhdsLT_neBot_of_exists_lt ⟨s,hst⟩
  symm
  apply leftLim_eq_of_tendsto
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [self_mem_nhdsWithin,(lt_mem_nhds hst).filter_mono nhdsWithin_le_nhds]
    with v hv hs
  exact (line_quiet hp u (le_of_lt hs) fun w hw => hq w ⟨hw.1,hw.2.trans_lt hv⟩).symm

lemma restrict_visits (h : visits u p w i l) (hw : Ioc r s ⊆ w)
    (ha : ∀ v ∈ w, r < v) (hq : ∀ v ∈ w, ring p.1.1 i v → v ≤ s) :
    visits u p (Ioc r s) i l := by
  cases l with
  | nil => exact fun v hv => h v (hw hv)
  | cons z l =>
    obtain ⟨t,ht,hr,hl,hz,hs⟩ := h
    have he : w ∩ Iio t = Ioc r s ∩ Iio t := by
      ext v
      exact ⟨fun hv => ⟨⟨ha v hv.1,le_trans (le_of_lt hv.2) (hq t ht hr)⟩,hv.2⟩,
        fun hv => ⟨hw hv.1,hv.2⟩⟩
    exact ⟨t,⟨ha t ht,hq t ht hr⟩,hr,fun v hv => hl v (hw hv),hz,he ▸ hs⟩

lemma visits_site (hp : good p.1.1) (hw : w ⊆ Iic T)
    (h : visits u p w i l) :
    (selected p.1.1 (retainedParents u T p) w i).2.1 =
      i + (l.map (retainedParents u T p)).sum := by
  rw [selected_end,follows_selected (visits_follows hp hw h)]

end TetrominoDeposition.Cell
