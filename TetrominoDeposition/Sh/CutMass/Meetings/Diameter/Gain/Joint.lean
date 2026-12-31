/- Le Chen. IV.1(1). Use positive association inside each individual test box. Book, Chapters
16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Gain.Read
public import TetrominoDeposition.Shells.Diameter.Association
public import TetrominoDeposition.Shells.AxisShift.Closure
public import TetrominoDeposition.Shells.ClockLaw.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.Ramp.Amplify

open Graphical Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Diameter (Region ClockLaw)
open Crossing.Confined
open Refill (cost)

universe u

variable {μ : Measure AxisZ} [IsProbabilityMeasure μ] {p : ℝ}

/-- Only the first factor needs locality. All the remaining tests are
increasing for insertions inside any one of the overlapping boxes. -/
lemma together {ι : Type} (law : ClockLaw μ) (hp : 0 < p)
    (R : ι → Region) (E : ι → Set AxisZ)
    (h : ∀ i, (R i).lo < (R i).hi ∧ (R i).sites.Finite ∧ MeasurableSet (E i) ∧
      (R i).Local (fun X => X ∈ E i) ∧ (∀ B : Region, B.Increasing (E i)) ∧
      p ≤ μ.real (E i)) (s : Finset ι) :
    p ^ s.card ≤ μ.real {X | ∀ i ∈ s, X ∈ E i} := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let U := {X | ∀ j ∈ s, X ∈ E j}
    have hu : MeasurableSet U := by
      have he : U = ⋂ j ∈ s, E j := by ext; simp [U]
      rw [he]
      exact MeasurableSet.biInter s.countable_toSet fun j _ => (h j).2.2.1
    have hv : (R i).Increasing U := by
      intro X Y hX hY t ht z hz hq hn hE j hj
      exact (h j).2.2.2.2.1 _ X Y hX hY t ht z hz hq hn (hE j hj)
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := h i
    have heq : {X | ∀ j ∈ insert i s, X ∈ E j} = E i ∩ U := by ext; simp [U]
    rw [Finset.card_insert_of_notMem hi,pow_succ',heq]
    exact (mul_le_mul hf ih (pow_pos hp _).le measureReal_nonneg).trans
      (law.association _ ha hb _ _ hc hu hd (he _) hv)

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {S : Scales} {v D s : ℝ}

lemma test_family (hn : Clocks P N) (hp : 0 < p) (hs : 0 < s)
    (hu : ∀ a : ℝ, ∀ x : ℤ, p ≤ (P.prod P).real
      {ω | AllPairs S v D s a x (Prod.map (film N) (film N) ω)})
    {ι : Type} (I : Finset ι) (a : ι → ℝ) (x : ι → ℤ) :
    p ^ I.card ≤ (P.prod P).real {ω | ∀ i ∈ I, AllPairs S v D s (a i) (x i)
      (Prod.map (film N) (film N) ω)} := by
  let Q := P.map (film N)
  have hm := Cell.all_true (physicalInputs Ω P N hn (10,false) (Or.inl rfl))
  have hf : Measurable (film N) := Cell.stored_meas hm
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have law : ClockLaw (Q.prod Q) := by
    unfold Q
    rw [Measure.map_prod_map _ _ hf hf]
    exact clockLawSupply axisShift _ Ω P N _ hm
  let R := fun i => Region.mk (a i) (a i+s) (siteWindow (x i) (D*S.W s))
  choose E he hl hi hpr using fun i => reader_unit hn (hu (a i) (x i))
  have hread : Reads (fun X => ∀ i ∈ I, AllPairs S v D s (a i) (x i) X)
      {X | ∀ i ∈ I, X ∈ E i} := by
    refine ⟨?_,fun X hX => forall_congr' fun i => forall_congr' fun _ => (he i).2 X hX⟩
    rw [show {X | ∀ i ∈ I, X ∈ E i} = ⋂ i ∈ I, E i by ext; simp]
    exact MeasurableSet.biInter I.countable_toSet fun i _ => (he i).1
  exact (together law hp R E (fun i => ⟨lt_add_of_pos_right _ hs,Diameter.site_finite _ _,
    (he i).1,hl i,hi i,hpr i⟩) I).trans_eq (mass hn hread)

end TetrominoDeposition.Sh.Ramp.Amplify
