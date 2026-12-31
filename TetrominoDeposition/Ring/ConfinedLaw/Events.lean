/-
Le Chen. Measurable connection tests on finite ring words and their line law. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.ConfinedLaw.Target
public import TetrominoDeposition.Ring.Lift.RingLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring.Confined

open Graphical Lift

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure S} {Q : Measure T} {α : unitInterval}
  {N : S → Counts} {B : S → Cell.Bits} {M : T → Counts} {D : T → Cell.Bits}

attribute [local instance] Lift.wordSpace Lift.wordSingleton

lemma window_prefix_meas (L : ℕ) [NeZero L] (t : Time) :
    Measurable (fun p : Counts × Cell.Bits => word L p.1 p.2 t) := by
  let f := fun k (p : Counts × Cell.Bits) => (List.range k).map (letter L p.1 p.2)
  have mf : Measurable (uncurry f) := measurable_from_prod_countable_right (prefix_meas L)
  have mk : Measurable (fun p : Counts × Cell.Bits => total (sites L p.1) t) :=
    (measurable_pi_apply t).comp ((total_meas L).comp ((sites_meas L).comp measurable_fst))
  simpa only [comp_def,uncurry,f,id_eq,word] using mf.comp (mk.prodMk measurable_id)

lemma window_word_meas (L : ℕ) [NeZero L] (s t : Time) :
    Measurable (fun p : Counts × Cell.Bits =>
      (word L p.1 p.2 t).drop (total (sites L p.1) s)) := by
  have mk : Measurable (fun p : Counts × Cell.Bits => total (sites L p.1) s) :=
    (measurable_pi_apply s).comp ((total_meas L).comp ((sites_meas L).comp measurable_fst))
  have md : Measurable (fun p : ℕ × List (Letter L) => p.2.drop p.1) :=
    measurable_of_countable _
  exact md.comp (mk.prodMk (window_prefix_meas L t))

/-- Test the entire dropped word, including all endpoint pairs at once. -/
lemma dropped_event (hm : MarkedClocks α Q M D) (L : ℕ) [NeZero L] (s t : Time)
    (A : List (Letter L) → Prop) :
    MeasurableSet {ω | A ((word L (M ω) (D ω) t).drop (total (sites L (M ω)) s))} := by
  have h : Measurable (fun ω => (M ω,D ω)) := hm.1.1.prodMk hm.2.1
  exact ((window_word_meas L s t).comp h) (to_countable {w | A w}).measurableSet

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The same local reader on all regular records transfers the entire
connection event, including simultaneous requirements on different pairs. -/
lemma connection_events (L : ℕ) [NeZero L] (I J : Set ℤ) (h : ℝ) (s t : Time)
    {E : Set (Cell.Observation → ℕ)} (me : MeasurableSet E)
    (hl : ∀ n b, regular n → (localData J s t id n b ∈ E ↔
      joins I J h (traceLine n b s (Ioc s t))))
    (hr : ∀ m r, regular m →
      let w := (word L m r t).drop (total (sites L m) s)
      (localData J s t (rep L) m r ∈ E ↔ joins I J h (traceRing w)) ∧
      (localData J s t (rep L) m r ∈ E ↔ joins I J h (traceRing (doubled w))))
    (hn : MarkedClocks α P N B) (hm : MarkedClocks α Q M D)
    (hd : let X := fun ω => localData J s t id (N ω) (B ω)
          let Y := fun ω => localData J s t (rep L) (M ω) (D ω)
          Measurable X ∧ Measurable Y ∧ IdentDistrib X Y P Q) :
    let X := fun ω => localData J s t id (N ω) (B ω)
    let Y := fun ω => localData J s t (rep L) (M ω) (D ω)
    let w := fun ω => (word L (M ω) (D ω) t).drop (total (sites L (M ω)) s)
    let F := {ω | joins I J h (traceLine (N ω) (B ω) s (Ioc s t))}
    let G := {ω | joins I J h (traceRing (w ω))}
    let H := {ω | joins I J h (traceRing (doubled (w ω)))}
    Measurable X ∧ Measurable Y ∧ IdentDistrib X Y P Q ∧
    NullMeasurableSet F P ∧ MeasurableSet G ∧ MeasurableSet H ∧
    (F =ᵐ[P] X ⁻¹' E) ∧ (G =ᵐ[Q] Y ⁻¹' E) ∧ (H =ᵐ[Q] Y ⁻¹' E) ∧
    P F = Q G ∧ P F = Q H := by
  intro X Y w F G H
  obtain ⟨mx,my,he⟩ := hd
  have ef : F =ᵐ[P] X ⁻¹' E := by
    filter_upwards [regular_ae hn.1] with ω hω
    exact (hl (N ω) (B ω) hω).symm
  have eg : G =ᵐ[Q] Y ⁻¹' E := by
    filter_upwards [regular_ae hm.1] with ω hω
    exact (hr (M ω) (D ω) hω).1.symm
  have eh : H =ᵐ[Q] Y ⁻¹' E := by
    filter_upwards [regular_ae hm.1] with ω hω
    exact (hr (M ω) (D ω) hω).2.symm
  have eq : P F = Q (Y ⁻¹' E) := (measure_congr ef).trans (he.measure_mem_eq me)
  exact ⟨mx,my,he,(mx me).nullMeasurableSet.congr ef.symm,
    dropped_event hm L s t (fun v => joins I J h (traceRing v)),
    dropped_event hm L s t (fun v => joins I J h (traceRing (doubled v))),
    ef,eg,eh,eq.trans (measure_congr eg).symm,eq.trans (measure_congr eh).symm⟩

end TetrominoDeposition.Ring.Confined
