/-
Le Chen. T:sh-order, W1–W3, IV.2 for two copies. Book, Chapter 20. One support for all
lists of exchanges, on the clock space of the exchange input. The windows adapt
Shells.Variables.RepresentativeSlab to the square cost. The support adapts
Shells.Variables.Common.sound_ae to samples which are already regular axes.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Preparation
public import TetrominoDeposition.Sh.UprightShellsProofTesting
public import TetrominoDeposition.Shells.Variables.RepresentativeSlab
public import TetrominoDeposition.Exchange.OperationsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.Square

open Cell (AxisZ Copies RecordZ)
open Graphical (Counts Clocks)
open Exchange (Clock values)
open Sh.AnchorShell (marked record halfLaw halfLaw_eq record_mp half_prob count_clocks)
open Selected (GoodHalf)
open HistoryJoin (count)

/-- The measurable part of the square tests. -/
lemma Supplied.readings {Q S v F ε C m E} (he : Supplied Q S v F ε C m E) :
    BarSwap.Readings Q C E := ⟨he.one,he.meas,he.tail⟩

/-- Each band of each assigned axis has an exchanged representative
which passes the test of III.3 on the whole line. -/
theorem assigned_windows {Q S v F ε C m E} (hs : Scales.Physical S v)
    (he : Supplied Q S (v 0) F ε C m E) {D : ℝ} (hD : 1 ≤ D) {z : Copies}
    (hz : z ∈ support S.B E D) {j : ℕ} {ρ Z : ℝ}
    (hg : z ∈ good (Variables.reader S.B E) ρ Z D j) (I : Band) (L : List ℕ) (i : Bool) :
    Windows S (v 0) F ε C m I (allowance ρ Z I j) (side i (assign S.B D L z)) := by
  let n := ticket S.B E D I (readBand I z)
  have hp : readBand I z ∈ orbit S.B D I (trials S.B D I E n) := hz.2 I
  obtain ⟨M,hM⟩ := (orbit_read _ _ _ _ _).mp hp
  let w := assign S.B D M z
  let A := M.reverse ++ L
  have hA : assign S.B D A w = assign S.B D L z := by
    unfold w A
    rw [assign_append, undo]
  refine ⟨(hz.1 L i).1,(hz.1 L i).2 I,n,hg I,?_⟩
  intro k
  let s := signature I k A
  let R := representative I k s
  let Y := side i (assign S.B D R w)
  have hY : RegularAxis Y ∧ ∀ J, Clear J Y := by
    have := hz.1 (M ++ R) i
    rw [assign_append] at this
    exact this
  refine ⟨Y,hY.1,hY.2 I,?_,he.paths I n k Y hY.1 (hY.2 I) ?_⟩
  · intro p hp
    rw [← hA]
    exact (agreement hs hD I k A w i hp).symm
  · have hm := hM k s i
    rw [act_eq,half_band] at hm
    exact hm

section Fresh

variable {μ : Measure Clock} [IsProbabilityMeasure μ] {N : Clock → Counts}

/-- The two copies of the exchange input have the law of the readers. -/
lemma values_law {Q : Measure RecordZ} [IsProbabilityMeasure Q]
    (h : μ.map Subtype.val = Q.prod Q) :
    MeasurePreserving values (μ.prod μ) (pairLaw Q) := by
  have hs : MeasurePreserving (Subtype.val : Clock → AxisZ) μ (Q.prod Q) :=
    ⟨measurable_subtypeVal,h⟩
  exact hs.prod hs

lemma regular_trace {X : AxisZ} (h : RegularAxis X) (b : Bool) : Trace (side b X) := by
  obtain ⟨n,m,c,e,hn,hm,rfl⟩ := h
  cases b
  · exact trace_store hm e
  · exact trace_store hn c

lemma smooth_values (x : Clock × Clock) : Smooth (values x) := by
  intro i b
  cases i
  · exact regular_trace x.2.2 b
  · exact regular_trace x.1.2 b

/-- All exchanged axes are regular with quiet faces, outside one null
set of the clocks. This is not a statement about the image law. -/
lemma sound_fresh (h : Clocks μ N)
    (hq : μ.map Subtype.val = (halfLaw μ N).prod (halfLaw μ N)) (H : ℝ → ℝ) (D : ℝ) :
    ∀ᵐ x ∂μ.prod μ, Sound H D (values x) := by
  have := half_prob h
  let Q := halfLaw μ N
  unfold Sound
  refine ae_all_iff.mpr fun L => ae_all_iff.mpr fun i => ?_
  let f := fun x => side i (assign H D L (values x))
  have hl : ∀ᵐ x ∂μ.prod μ, ∀ b, HalfSupport (side b (f x)) := by
    refine ae_all_iff.mpr fun b => half_support (marked h)
      (f := fun x => side b (f x)) ?_ ?_
    · exact (side_law Q b).comp ((side_law (Q.prod Q) i).comp
        ((Cell.assignment_law (marked h) (L.map (cylinder H D))).comp (values_law hq)))
    · exact Eventually.of_forall fun x => smooth_assign (smooth_values x) H D L i b
  exact hl.mono fun x hx => ⟨half_regular hx,clear_all hx⟩

lemma support_fresh (h : Clocks μ N)
    (hq : μ.map Subtype.val = (halfLaw μ N).prod (halfLaw μ N)) {S v F ε C m E}
    (he : Supplied (halfLaw μ N) S v F ε C m E) (D : ℝ) :
    ∀ᵐ x ∂μ.prod μ, values x ∈ support S.B E D := by
  have := half_prob h
  filter_upwards [sound_fresh h hq S.B D,(values_law hq).quasiMeasurePreserving.ae
    (BarSwap.pass_ae (marked h) he.readings S.B D)] with x h₁ h₂
  exact ⟨h₁,h₂⟩

end Fresh

universe u

/-- The slab input asks for clocks in one universe. The law of a half
record does not depend on the space which carries it. -/
lemma lift_clocks {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (h : Clocks P N) :
    ∃ (Λ : Type u) (_ : MeasurableSpace Λ) (R : Measure Λ) (_ : IsProbabilityMeasure R)
      (M : Λ → Counts), Clocks R M := by
  have hd : MeasurePreserving (ULift.down : ULift.{u} Ω → Ω) (P.map ULift.up) P := by
    refine ⟨measurable_down,?_⟩
    rw [Measure.map_map measurable_down measurable_up]
    exact Measure.map_id
  have hp : IsProbabilityMeasure (P.map (ULift.up : Ω → ULift.{u} Ω)) :=
    ⟨by rw [Measure.map_apply measurable_up MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hg : ∀ᵐ w ∂P, GoodHalf (record N w) :=
    (Graphical.regular_ae h).mono fun w hw => ⟨N w,Sh.full,hw,rfl⟩
  exact ⟨ULift.{u} Ω,inferInstance,P.map ULift.up,hp,count ∘ (record N ∘ ULift.down),
    count_clocks h ((record_mp h).comp hd) (hd.quasiMeasurePreserving.ae hg)⟩

lemma lifted_costs {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {S : Scales} {g : ℝ → ℝ}
    (input : Sh.AnchorSlabCosts.{u}) (hg : Sh.Cuts.Speed.{u} g) (hs : S.Physical g)
    (h : Clocks P N) : LineCosts (halfLaw P N) S g := by
  obtain ⟨Λ,_,R,_,M,hM⟩ := lift_clocks.{u} h
  rw [halfLaw_eq h hM]
  exact line_costs input hg hs hM

end TetrominoDeposition.Shells.Variables.Square
