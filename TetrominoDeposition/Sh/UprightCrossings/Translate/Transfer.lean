/-
Le Chen. T:sh-order, I13e–g. D3. Translate the addition on every quiet input and
admissible seed. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Translate.Success
public import TetrominoDeposition.Sh.UprightCrossings.Translate.Change
public import TetrominoDeposition.Sh.UprightCrossings.Translate.Motion

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Crossing

open Shells
open Cell (AxisZ Tag)
open Shells.Variables (Scales)
open Shells.Diameter (Region)
open Shells.Lines (Clock Datum Adds Agree Change Coupled Allowed)

open Insertion

namespace Strip

variable {μ : Measure AxisZ} {m : Motion μ} {q : Strip}
  {V : Type} [MeasurableSpace V] {read : Reader} {draw : Code → V → Code}
  {U : Clock → V → Points} {f g : Clock → V → Clock} {X Y : Clock} {x : V}

def ends (q : Strip) (X : Clock) := Common.QuietEnds q.a (q.d*q.r) X.1

def nonzero (q : Strip) (read : Reader) (draw : Code → V → Code) (X : Clock) (x : V) : Prop :=
  Avoids (q.a,q.z) 0 (q.code read draw X x)

lemma ends.left (h : q.ends X) : ∀ z, ¬ Launch X.1 q.a z := fun z => (h z).1

lemma ends.pull (h : q.ends X) (m : Motion μ) :
    Common.QuietEnds 0 q.band.span (m.pull q X).1 := by
  rintro ⟨i,e⟩
  refine ⟨Selected.zero_quiet _ _,?_⟩
  rw [m.align q h.left,zero_add,add_comm q.band.span]
  exact (h (i+q.z,e)).2

omit [MeasurableSpace V] in
lemma nonzero.eq (h : q.nonzero read draw X x) :
    q.points read draw X x = q.proposed read draw X x := by
  refine Set.Subset.antisymm (fun _ he => he.1) ?_
  rintro ⟨t,z⟩ ht
  exact ⟨ht,fun he => h z (by change t = 0 at he; subst t; exact ht)⟩

lemma proposals (hr : Extraction read) (hq : 0 < q.d*q.r)
    (hc : Change q.home.core U f) (hx : q.ends X)
    (ha : Adds (U (m.pull q X) x) (m.pull q X) (f (m.pull q X) x)) :
    related q (q.proposed read (recover q.band read f) X x) (U (m.pull q X) x) := by
  intro t z
  change Holds (recover q.band read f (read q.band (q.a,q.z) X.1) x)
    (t-q.a) (z.1-q.z,z.2) ↔ _
  rw [m.pull_read q hr hq]
  exact recover_adds hr hq hc (hx.pull m) ha _ _

lemma avoids_of_output (hr : Extraction read) (hq : 0 < q.d*q.r)
    (hc : Change q.home.core U f) (hx : q.ends X)
    (ha : Adds (U (m.pull q X) x) (m.pull q X) (f (m.pull q X) x))
    (hy : ∀ z, ¬ Launch (f (m.pull q X) x).1 (-q.a) z) :
    q.nonzero read (recover q.band read f) X x := by
  intro z hz
  have hu := (proposals hr hq hc hx ha 0 z).mp hz
  rw [zero_sub] at hu
  exact hy _ ((ha.2 _ _).mpr (.inr hu))

lemma transfer (hr : Extraction read) (hq : 0 < q.d*q.r)
    (hc : Change q.home.core U f)
    (hg : Change q.core (q.points read (recover q.band read f)) g)
    (hx : q.ends X) (hn : q.nonzero read (recover q.band read f) X x)
    (ha : Adds (U (m.pull q X) x) (m.pull q X) (f (m.pull q X) x)) :
    let W := q.points read (recover q.band read f) X x
    Adds W X (g X x) ∧ aligned q (g X x).1 (f (m.pull q X) x).1 ∧
      related q W (U (m.pull q X) x) := by
  intro W
  have hu : related q W (U (m.pull q X) x) := by
    unfold W
    rw [hn.eq]
    exact proposals hr hq hc hx ha
  have h₀ := m.align q hx.left
  have h₁ : Adds W X (g X x) := by
    apply hg.adds
    rintro ⟨t,z⟩ ht ⟨i,e⟩ hl
    have he := h₀ (t-q.a) (i-q.z) e
    rw [sub_add_cancel,sub_add_cancel] at he
    exact ha.1 _ ((hu _ _).mp ht) _ (he.mpr hl)
  refine ⟨h₁,?_,hu⟩
  intro t i e
  rw [ha.2,h₁.2,h₀,hu,add_sub_cancel_right,add_sub_cancel_right]

end Strip

end TetrominoDeposition.Sh.Upright.Crossing
