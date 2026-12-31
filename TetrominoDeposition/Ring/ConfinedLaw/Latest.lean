/-
Le Chen. Measurable selection of the latest visible colour index. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConfinedLaw.Indices

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Confined

open Graphical Lift

def finalIndex (D : Data) (s t : Time) (x : ℤ) (w : Set Time) (p : Index) : Prop :=
  active D s t x w p ∧ ∀ r, active D s t x w r → point D s t x r ≤ point D s t x p

variable {n : Counts} {b : Cell.Bits} {s t u : Time} {x : ℤ} {J : Set ℤ}
  {w : Set Time} {p : Index}

lemma silent_indices (hn : regular n) (hx : x ∈ J) (hw : w ⊆ Ioc s t) :
    (∀ p, ¬active (localData J s t id n b) s t x w p) ↔
      ∀ u ∈ w, ¬cover n (Cell.marks b) x u := by
  constructor
  · intro no v hv hc
    obtain ⟨p,hp,_⟩ := active_index hn b hx hw hv (Cell.cover_iff.mp hc)
    exact no p hp
  · intro no p hp
    exact no _ hp.2 (Cell.cover_iff.mpr (active_fire hn hx hp).1)

lemma index_last (hn : regular n) (hx : x ∈ J) (hw : w ⊆ Ioc s t)
    (hp : finalIndex (localData J s t id n b) s t x w p) :
    Last n (Cell.marks b) x w (point (localData J s t id n b) s t x p) x (Cell.cell p.1) := by
  refine ⟨hp.1.2,active_fire hn hx hp.1,by simp [(Cell.cell_data _).1],?_⟩
  intro v hv hc
  obtain ⟨r,hr,he,_⟩ := active_index hn b hx hw hv (Cell.cover_iff.mp hc)
  exact he.ge.trans (hp.2 r hr)

lemma last_index (hn : regular n) (b : Cell.Bits) (hx : x ∈ J) (hw : w ⊆ Ioc s t)
    (hu : u ∈ w) (hr : ring n x u) (hl : ∀ v ∈ w, cover n (Cell.marks b) x v → v ≤ u) :
    ∃ p : Index, finalIndex (localData J s t id n b) s t x w p ∧
      point (localData J s t id n b) s t x p = u ∧ Cell.cell p.1 = Cell.marks b (x,leftLim (n x) u) := by
  obtain ⟨p,hp,he,hb⟩ := active_index hn b hx hw hu hr
  refine ⟨p,⟨hp,?_⟩,he,congrArg Cell.cell hb⟩
  intro r h
  exact (hl _ h.2 (Cell.cover_iff.mpr (active_fire hn hx h).1)).trans_eq he.symm

lemma point_meas (s t : Time) (x : ℤ) (p : Index) :
    Measurable (fun D => point D s t x p) :=
  (measurable_arrival x t p.2).comp
    (show Measurable (fun D => channel D s p.1) from
      Measurable.of_eval fun i => Measurable.of_eval fun u => measurable_pi_apply ((i,p.1),s,u))

variable {W : Data → Set Time}

/-- For recursive calls the right endpoint itself is a launch time. -/
def readable (s t : Time) (W : Data → Set Time) : Prop :=
  ∀ x p, MeasurableSet {D | point D s t x p ∈ W D}

lemma readable.initial (s t : Time) : readable s t (fun _ => Ioc s t) :=
  fun x p => point_meas s t x p measurableSet_Ioc

lemma readable.earlier (s t : Time) (x : ℤ) (p : Index) :
    readable s t (fun D => Ioo s (point D s t x p)) :=
  fun z r => (measurableSet_lt measurable_const (point_meas s t z r)).inter
    (measurableSet_lt (point_meas s t z r) (point_meas s t x p))

lemma active_meas (hw : readable s t W) (x : ℤ) (p : Index) :
    MeasurableSet {D | active D s t x (W D) p} :=
  (measurableSet_lt measurable_const (measurable_pi_apply ((x,p.1),s,t))).inter (hw x p)

lemma finalIndex_meas (hw : readable s t W) (x : ℤ) (p : Index) :
    MeasurableSet {D | finalIndex D s t x (W D) p} :=
  (active_meas hw x p).inter (test_forall fun r => test_imp (active_meas hw x r)
    (measurableSet_le (point_meas s t x r) (point_meas s t x p)))

end TetrominoDeposition.Ring.Confined
