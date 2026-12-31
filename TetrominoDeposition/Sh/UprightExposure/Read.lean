/-
Le Chen. I10i V.1. Book, Chapter 20. Adapts
Shells.Selected.{Trace,InspectPass,InspectTrace} and Sh.UprightMeet.Inspect for upright
payments.
-/
module

public import TetrominoDeposition.Shells.Selected.Expose
public import TetrominoDeposition.Sh.UprightMeet.InspectChosen

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace

open Shells
open Shells.Selected hiding Chosen Observed Avoiding Exposure Draw
open Cell (AxisZ)
open Diameter (slab)

open Diameter (slab_on Visible layer_const Script readHistory readSet readHistory_iff readHistory_valid)
open Meet (inspect_chosen)

variable {m : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ} {right : Bool}
  {T v a t : ℝ} {X : AxisZ} {p q : History} {L : Test}

lemma chosen_slab (hp : Chosen T site r right X p) : slab 0 T X p := hp.1.1

lemma chosen_sites (hp : Chosen T site r right X p) (hq : Chosen T site r right X q)
    (c : Layer) (hc : p.On none c) : p.site c = q.site c := by
  have h := hp.2 q hq.1 c hc
  have k := hq.2 p hp.1 c
    ((slab_on (chosen_slab hq)).mpr ((slab_on (chosen_slab hp)).mp hc))
  cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h k
  · exact le_antisymm h k
  · exact le_antisymm k h

private lemma script_pay (a b : Layer) (k : Script) :
    Measurable (fun X => pay (readHistory a b k X)) := by
  simp only [pay, Bar.historyReward, readHistory, List.map_map, Function.comp_def,
    Diameter.readDecision, Bar.actionReward]
  exact measurable_const

private lemma script_obs (a b : Layer) (k : Script) :
    Diameter.Observed id (readHistory a b k) :=
  ⟨Diameter.read_start a b k, Diameter.read_finish a b k,
    (measurable_of_countable (fun j : ℤ => (j : ℝ))).comp (Diameter.read_reward a b k),
    fun _ hc => Diameter.read_site a b k hc⟩

lemma inspect_pass {E : AxisZ → History → Prop}
    (h : ∀ p, Diameter.Observed id p → Visible id (fun X => E X (p X))) :
    Visible id (fun X => ∃ p, Passes v a t L X p ∧ E X p) := by
  let i := before a
  let b := after (a+t)
  have H : Visible id (fun X => ∃ k, X ∈ readSet i b k ∧
      (v*((a+t)-a) - pay (readHistory i b k X) ≤ L.cap ∧
      ∀ j, (readHistory i b k X).site (L.cut j) ∈ L.allowed j) ∧ E X (readHistory i b k X)) := by
    refine Visible.ex fun k => (Visible.of_meas (Diameter.readSet_meas i b k)).and ?_
    have hp := script_obs i b k
    exact Visible.and (Visible.and
      (Visible.of_meas (measurableSet_le (measurable_const.sub (script_pay i b k)) measurable_const))
      (Visible.all fun j => Visible.of_meas ((hp.site _ (layer_const (L.cut j)))
        (Set.to_countable _).measurableSet))) (h _ hp)
  refine H.congr fun X hX => ⟨?_,?_⟩
  · rintro ⟨k,hk,ht,he⟩
    exact ⟨_,⟨readHistory_valid hX hk,ht⟩,he⟩
  · rintro ⟨p,⟨hp,ht⟩,he⟩
    obtain ⟨k,hk,rfl⟩ := (readHistory_iff hX).mp hp
    exact ⟨k,hk,ht,he⟩

lemma passing_reads (L : Test) (v a t : ℝ) :
    ∃ E, Reads (fun X => ∃ p, Passes v a t L X p) E := by
  have h := inspect_pass (L := L) (v := v) (a := a) (t := t)
    (E := fun _ _ => True) fun _ _ => Visible.const _
  exact h.congr fun _ _ => by simp

lemma avoiding_reads (L : Test) (v : ℝ) (site : Fin m → ℤ) (r : Fin m → ℝ)
    (right : Bool) (h : Icc (before a) (after (a+t)) ⊆ Icc (before 0) (after (0+T))) :
    ∃ F, Reads (Avoiding v T a t site r right L) F := by
  have H : Visible id (fun X => ∃ q, Chosen T site r right X q ∧
      ∃ p, Passes v a t L X p ∧ StandsApart a t X p q) :=
    inspect_chosen fun q hq => inspect_pass fun p hp => inspect_apart hp hq
  refine H.congr fun X hX => ⟨?_,?_⟩
  · rintro ⟨q,hq,p,hp,ha⟩
    exact ⟨q,p,hq,hp,(apart_iff hX hp.1 (chosen_slab hq) h).mpr ha⟩
  · rintro ⟨q,p,hq,hp,ha⟩
    exact ⟨q,hq,p,hp,(apart_iff hX hp.1 (chosen_slab hq) h).mp ha⟩

variable {n : ℕ}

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

end TetrominoDeposition.Sh.Upright.Trace
