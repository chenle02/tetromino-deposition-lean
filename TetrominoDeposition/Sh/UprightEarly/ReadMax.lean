/- Le Chen. I12b. A measurable maximum from countable scripts on a fixed interval. -/
module

public import TetrominoDeposition.Sh.UprightEarly.Core

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

open Graphical Shells
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

open Diameter

def domain (m : Counts) (a b : Layer) (I : Set ℤ) : Set History :=
  {p | path m a b p ∧ p.start ∈ I}

/-- Select the unique maximum value. Ties between realizing histories
need no order. Only the assertion on good configurations uses finiteness. -/
lemma readMax (a b : Layer) (I : Counts → Set ℤ)
    (hi : ∀ i, MeasurableSet {m | i ∈ I m}) (v : History → ℕ)
    (hv : ∀ i : Script, Measurable fun m => v (readHistory a b i (axis m))) :
    ∃ K : Counts → ℝ, Measurable K ∧ ∀ m, good m →
      (domain m a b (I m)).Finite → (domain m a b (I m)).Nonempty →
      IsGreatest ((fun p => (v p : ℝ)) '' domain m a b (I m)) (K m) := by
  let hit (m : Counts) (k : ℕ) := ∃ i : Script, axis m ∈ readSet a b i ∧
    i.1 ∈ I m ∧ v (readHistory a b i (axis m)) = k
  have hh (k : ℕ) : MeasurableSet {m | hit m k} :=
    test_exists fun i => ((readSet_meas a b i).preimage axis_meas).inter
      ((hi i.1).inter (measurableSet_eq_fun (hv i) measurable_const))
  let win (m : Counts) (k : ℕ) := hit m k ∧ ∀ j, hit m j → j ≤ k
  refine ⟨fun m => pick (win m) (fun k => (k : ℝ)) 0,
    measurable_pick (p := win) (f := fun _ k => (k : ℝ)) (a := fun _ => 0)
      (fun k => (hh k).inter (test_forall fun j => test_imp (hh j) (test_const (j ≤ k))))
      (fun _ => measurable_const) measurable_const, ?_⟩
  intro m hm hf hn
  have he (k : ℕ) : hit m k ↔ k ∈ v '' domain m a b (I m) := by
    constructor
    · rintro ⟨i,hi',hs,he⟩
      exact ⟨_,⟨readHistory_valid (axis_regular hm.1) hi',hs⟩,he⟩
    · rintro ⟨p,⟨hp,hs⟩,rfl⟩
      obtain ⟨i,hi',rfl⟩ := (readHistory_iff (axis_regular hm.1)).mp hp
      exact ⟨i,hi',hs,rfl⟩
  obtain ⟨p,hp,hmax⟩ := Set.exists_max_image _ v hf hn
  have hw : win m (v p) := by
    refine ⟨(he _).mpr ⟨p,hp,rfl⟩, fun j hj => ?_⟩
    obtain ⟨q,hq,rfl⟩ := (he j).mp hj
    exact hmax q hq
  dsimp only
  rw [pick_eq _ _ (show uniqueAt (win m) (v p) from
    ⟨hw,fun j hj => le_antisymm (hw.2 _ hj.1) (hj.2 _ hw.1)⟩)]
  refine ⟨⟨p,hp,rfl⟩,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact Nat.cast_le.mpr (hmax q hq)

lemma domain_finite (P : UprightPaths.{u}) {m : Counts} (hm : good m)
    {a b : Layer} (hab : Span a b) {I : Set ℤ} (hI : I.Finite) :
    (domain m a b I).Finite := by
  refine (hI.biUnion fun i _ => ((P.geometry.2 _ hm).2 a b hab).1 i).subset ?_
  exact fun p hp => mem_iUnion₂.mpr ⟨p.start,hp.2,hp.1,rfl⟩

lemma starts_finite (d : Data) : {i | d.starts i}.Finite := by
  refine ((Set.finite_range d.list.site).insert d.list.j).subset ?_
  rintro i (hi|⟨k,rfl⟩)
  · exact .inl hi
  · exact .inr ⟨k,rfl⟩

lemma box_finite (r : ℝ) : {i : ℤ | |(i : ℝ)| ≤ r}.Finite := by
  refine (Set.finite_Icc ⌈-r⌉ ⌊r⌋).subset ?_
  intro i hi
  exact ⟨Int.ceil_le.mpr (abs_le.mp hi).1,Int.le_floor.mpr (abs_le.mp hi).2⟩

end TetrominoDeposition.Sh.Upright.Cuts
