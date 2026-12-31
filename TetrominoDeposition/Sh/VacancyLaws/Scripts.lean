/- Le Chen. X1b. Read attained values on countably many scripts, with separate vacancy flags. -/
module

public import TetrominoDeposition.Sh.Anchor.Reader
public import TetrominoDeposition.Sh.Anchor.Extremes
public import TetrominoDeposition.Sh.VacancyLawsTarget
public import TetrominoDeposition.Exchange.PriceIdentity.RelJumpModels

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open Exchange.PriceIdentity MeasureTheory
namespace Observe

variable {E : Type*} [MeasurableSpace E] {G : Set E}

/-- Select a value in the range of the offers, so equal maximizing
scripts give a single candidate for the reader. -/
def readBest {ι : Type*} [Countable ι] (u : ι → ℝ) (P : E → ι → Prop)
    (hP : ∀ i, MeasurableSet {z | P z i}) {S : E → Set ℝ} {v : E → WithBot ℝ}
    (hs : ∀ z ∈ G, ∀ r, r ∈ S z ↔ ∃ i, P z i ∧ u i = r)
    (hv : ∀ z ∈ G, Best (S z) (v z)) : RWbMeas G v := by
  letI : Countable (range u) := (Set.countable_range u).to_subtype
  let win := fun z (r : range u) => (∃ i, P z i ∧ u i = r.val) ∧ ∀ j, P z j → u j ≤ r.val
  have hm (r : range u) : MeasurableSet {z | win z r} :=
    (test_exists fun i => (hP i).inter (test_const (u i = r.val))).inter
      (test_forall fun j => test_imp (hP j) (test_const (u j ≤ r.val)))
  refine ⟨{z | ∀ i, ¬P z i},fun z => pick (win z) Subtype.val 0,
    test_forall (fun i => (hP i).compl),
    measurable_pick hm (fun _ => measurable_const) measurable_const,?_,?_⟩
  · intro z hz
    rcases hv z hz with ⟨he,eq⟩|⟨r,hr,eq⟩
    · exact iff_of_true eq fun i hi => (he ▸ (hs z hz _).mpr ⟨i,hi,rfl⟩ : u i ∈ (∅ : Set ℝ)).elim
    obtain ⟨i,hi,_⟩ := (hs z hz _).mp hr.1
    exact iff_of_false (by simp [eq]) fun he => he i hi
  intro z hz
  rcases hv z hz with ⟨he,eq⟩|⟨r,hr,eq⟩
  · have hw : ∀ a, ¬ win z a := fun a ha =>
      (he ▸ (hs z hz _).mpr ha.1 : a.val ∈ (∅ : Set ℝ)).elim
    rw [eq,pick_default _ _ hw]; rfl
  obtain ⟨i,hi,ei⟩ := (hs z hz _).mp hr.1
  have hw : uniqueAt (win z) ⟨r,i,ei⟩ := by
    refine ⟨⟨⟨i,hi,ei⟩,fun j hj => hr.2 ((hs z hz _).mpr ⟨j,hj,rfl⟩)⟩,?_⟩
    intro a ha
    exact Subtype.ext (le_antisymm (hr.2 ((hs z hz _).mpr ha.1)) (ei ▸ ha.2 i hi))
  rw [eq,pick_eq _ _ hw]; rfl

open Shells.Diameter
variable {Z : E → Probe.Input}

def readArrival (hZ : Measurable Z) (hn : ∀ z ∈ G, good (Z z).1) (A : Sources) (x : ℤ) :
    RWbMeas G (fun z => arrival (Z z).1 A (Probe.lo (Z z)) (Probe.hi (Z z)) x) := by
  let P := fun z (i : Probe.Entry A) =>
    Probe.allowed A (Z z) i ∧ (Probe.hist (Z z) i.2).site (Probe.hi (Z z)) = x
  have hm (i : Probe.Entry A) : MeasurableSet {z | P z i} :=
    (((Probe.valid_meas i.2).inter (test_const (i.2.1 = A.site i.1))).inter
      (measurableSet_eq_fun (Probe.site_meas i.2 Probe.hi_meas) (measurable_const (a := x)))).preimage hZ
  refine readBest (Probe.value A) P hm ?_ (fun z hz => arrival_best (hn z hz) A _ _ x)
  intro z hz r
  constructor
  · rintro ⟨p,hp,hf,hx⟩
    obtain ⟨i,hi,rfl,rfl⟩ := Probe.complete (z := Z z) (hn z hz) hp hf
    exact ⟨i,⟨hi,hx⟩,rfl⟩
  rintro ⟨i,⟨hi,hx⟩,rfl⟩
  obtain ⟨hp,hf⟩ := Probe.sound (hn z hz) hi
  exact ⟨_,hp,hf,hx⟩

def readCont (hZ : Measurable Z) (hn : ∀ z ∈ G, good (Z z).1)
    (hs : ∀ z ∈ G, Span (Probe.lo (Z z)) (Probe.hi (Z z))) (x : ℤ) :
    RWbMeas G (fun z => Anchor.continuation (Z z).1 (Probe.lo (Z z)) (Probe.hi (Z z)) x) := by
  let P := fun z (i : Script) => Probe.valid (Z z) i ∧ i.1 = x
  have hm (i : Script) : MeasurableSet {z | P z i} :=
    ((Probe.valid_meas i).inter (test_const (i.1 = x))).preimage hZ
  let V := fun z => {r : ℝ | ∃ p, path (Z z).1 (Probe.lo (Z z)) (Probe.hi (Z z)) p ∧
    p.start = x ∧ r = pay p}
  refine readBest (S := V) (fun i : Script => (i.2.length : ℝ)) P hm ?_ ?_
  · intro z hz r
    constructor
    · rintro ⟨p,hp,hx,rfl⟩
      obtain ⟨i,hi,rfl⟩ := (readHistory_iff (axis_regular (hn z hz).1)).mp hp
      exact ⟨i,⟨hi,hx⟩,by simp [pay,readHistory]⟩
    rintro ⟨i,⟨hi,hx⟩,rfl⟩
    exact ⟨_,readHistory_valid (axis_regular (hn z hz).1) hi,hx,by simp [pay,readHistory]⟩
  intro z hz
  obtain ⟨v,hv,hm⟩ := cont_max (hn z hz) (hs z hz) x
  exact .inr ⟨v,hm,hv⟩

end Observe

end TetrominoDeposition.Sh.Vacancy
