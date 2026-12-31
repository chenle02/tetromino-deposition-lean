/- Le Chen. IV.1(1). All ordered pairs and the product of the stored laws. Book, Chapters 16
and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.GainTarget
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Return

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

variable {S : Scales} {v a t z A H D : ℝ}

/-- The same reader works for both the unit boxes and the final gain.
All endpoint choices are retained in a countable intersection. -/
lemma read (S : Scales) (v a t z A H D : ℝ) :
    let R := Region.mk a (a+t) (siteWindow z (D*S.W t))
    ∃ E : Set AxisZ, Reads (Gain S v a t z A H D) E ∧
      R.Local (fun X => X ∈ E) ∧ ∀ B : Region, B.Increasing E := by
  intro R
  let I := siteWindow z (A*S.W t)
  choose E he using fun (i j : I) =>
    link_read (before a) (before (a+t)) R.sites i j v (-(H*S.B t))
  refine ⟨⋂ i, ⋂ j, E i j, ⟨MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => (he i j).1,?_⟩,?_,?_⟩
  · intro X hX
    simp only [mem_iInter,fun i j => (he i j).2 X hX,Subtype.forall]
    rfl
  · intro X Y hX hY hh
    apply propext
    simp only [mem_iInter]
    exact forall_congr' fun i => forall_congr' fun j =>
      Iff.of_eq (link_local (he i j) X Y hX hY hh)
  · intro B X Y hX hY s hs w hw hq hn h
    simp only [mem_iInter] at h ⊢
    exact fun i j => link_increasing (he i j) B X Y hX hY s hs w hw hq hn (h i j)

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts}

abbrev film (N : Ω → Counts) := Cell.stored N (fun _ => full)

/-- Transfer a reader on regular axes back to the product sample. This is the two-endpoint version
of Confined.return_event. -/
lemma mass (hn : Clocks P N) {U : AxisZ → Prop} {E : Set AxisZ} (he : Reads U E) :
    ((P.map (film N)).prod (P.map (film N))).real E =
      (P.prod P).real {ω | U (Prod.map (film N) (film N) ω)} := by
  have hm : Measurable (film N) := Cell.stored_meas
    (Cell.all_true (physicalInputs Ω P N hn (10,false) (Or.inl rfl)))
  rw [measureReal_def,measureReal_def,Measure.map_prod_map _ _ hm hm,
    Measure.map_apply (hm.prodMap hm) he.1]
  refine congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := P)).ae (regular_ae hn),
    (Measure.quasiMeasurePreserving_snd (μ := P)).ae (regular_ae hn)] with w h₁ h₂
  have hx : RegularAxis (Prod.map (film N) (film N) w) := ⟨N w.1,N w.2,full,full,h₁,h₂,rfl⟩
  exact he.2 _ hx

lemma reader_unit (hn : Clocks P N) {p : ℝ} {x : ℤ}
    (hp : p ≤ (P.prod P).real {ω | AllPairs S v D t a x (Prod.map (film N) (film N) ω)}) :
    let R := Region.mk a (a+t) (siteWindow x (D*S.W t))
    ∃ E : Set AxisZ, Reads (AllPairs S v D t a x) E ∧ R.Local (fun X => X ∈ E) ∧
      (∀ B : Region, B.Increasing E) ∧ p ≤ ((P.map (film N)).prod (P.map (film N))).real E := by
  intro R
  obtain ⟨E,he,hl,hi⟩ := read S v a t x 1 1 D
  have hu : Reads (AllPairs S v D t a x) E := by
    refine ⟨he.1,fun X hx => ?_⟩
    simpa only [Gain,one_mul,AllPairs] using he.2 X hx
  exact ⟨E,hu,hl,hi,(mass hn hu).symm ▸ hp⟩

end TetrominoDeposition.Sh.Ramp.Amplify
