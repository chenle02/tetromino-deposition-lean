/-
Le Chen. L:mix-shell, from samples to records. The sample space of all regular clocks, with
infinitely many launches at every site, carries a diagram with the fraction of X. A property
of almost every point of it holds at the clocks of almost every record with the law of a
stored half, in particular after any exchange. The paths are regular at every point of this
space. On the space of all arrays the regular ones would not be a measurable set. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.Exchange
public import TetrominoDeposition.Mix.CutSwapLaw
public import TetrominoDeposition.Cell.ReadBack
public import TetrominoDeposition.Ages.BandCurvature

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Graphical (Counts regular)
open Cell (RecordZ Bits readCounts readBits stored storeField fieldOf)

universe v

/-- Regular counts with infinitely many launches at every site, with any marks. -/
def Plenty (c : Counts × Bits) : Prop := regular c.1 ∧ ∀ i k, ∃ t, k < c.1 i t

abbrev ClockSpace : Type v := ULift.{v} {c : Counts × Bits // Plenty c}

/-- The stored half of a record is that of regular clocks with infinitely many launches. -/
def Full (x : RecordZ) : Prop := ∃ c : Counts × Bits, Plenty c ∧ x = storeField (fieldOf c.1 c.2)

lemma full_read {x : RecordZ} (h : Full x) :
    Plenty (readCounts x, readBits x) ∧ x = storeField (fieldOf (readCounts x) (readBits x)) := by
  obtain ⟨⟨n, b⟩, ⟨hn, hu⟩, rfl⟩ := h
  dsimp only at hn hu ⊢
  rw [Cell.readCounts_store hn, Cell.readBits_eq hn hu]
  exact ⟨⟨hn, hu⟩, rfl⟩

/-- A measurable choice of clocks, almost surely regular, is a map into the clock space. -/
lemma lift_clocks {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → Counts × Bits} (hg : Measurable g) (h : ∀ᵐ ω ∂μ, Plenty (g ω)) :
    ∃ f : Ω → ClockSpace.{v}, Measurable f ∧ ∀ᵐ ω ∂μ, (f ω).down.1 = g ω := by
  classical
  obtain ⟨ω₀, h₀⟩ := h.exists
  obtain ⟨s, hs, ms, h1⟩ := h.exists_measurable_mem
  refine ⟨fun ω => ⟨if hω : ω ∈ s then ⟨g ω, h1 ω hω⟩ else ⟨g ω₀, h₀⟩⟩, measurable_up.comp ?_, ?_⟩
  · exact Measurable.dite (f := fun ω : s => (⟨g ω, h1 ω ω.2⟩ : {c // Plenty c}))
      (g := fun _ : (sᶜ : Set Ω) => (⟨g ω₀, h₀⟩ : {c // Plenty c}))
      ((hg.comp measurable_subtypeVal).subtype_mk) measurable_const ms
  · filter_upwards [hs] with ω hω
    simp only [hω, dite_true]

/-- A law on the clock space is known from the law of the clocks. -/
lemma clock_ext {μ ν : Measure ClockSpace.{v}}
    (h : μ.map (fun c => c.down.1) = ν.map (fun c => c.down.1)) : μ = ν := by
  have mr : Measurable fun c : ClockSpace.{v} => c.down.1 :=
    measurable_subtypeVal.comp measurable_down
  ext s hs
  obtain ⟨t, ht, e⟩ : ∃ t : Set (Counts × Bits), MeasurableSet t ∧
      s = (fun c : ClockSpace.{v} => c.down.1) ⁻¹' t := by
    obtain ⟨t, ht, e⟩ := measurable_up hs
    refine ⟨t, ht, ?_⟩
    ext c
    exact (Set.ext_iff.1 e c.down).symm
  rw [e, ← Measure.map_apply mr ht, h, Measure.map_apply mr ht]

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

lemma clocks_plenty : ∀ᵐ ω ∂X.law, Plenty (X.N ω, X.B ω) := by
  filter_upwards [Graphical.regular_ae X.clocks.1, Cell.sites_unbounded X.clocks.1] with ω h h'
  exact ⟨h, h'⟩

lemma clocks_measurable : Measurable fun ω => (X.N ω, X.B ω) :=
  X.clocks.1.1.prodMk X.clocks.2.1

/-- The clocks of X as a point of the clock space. -/
def toClock : S → ClockSpace.{v} := (lift_clocks (clocks_measurable X) (clocks_plenty X)).choose

lemma toClock_meas : Measurable (toClock X) :=
  (lift_clocks (clocks_measurable X) (clocks_plenty X)).choose_spec.1

lemma toClock_eq : ∀ᵐ ω ∂X.law, (toClock X ω).down.1 = (X.N ω, X.B ω) :=
  (lift_clocks (clocks_measurable X) (clocks_plenty X)).choose_spec.2

instance clock_prob : IsProbabilityMeasure (X.law.map (toClock X)) :=
  (Measure.isProbabilityMeasure_map_iff (toClock_meas X).aemeasurable).mpr inferInstance

/-- The diagram on the clock space with the fraction and the law of X. -/
def onClocks : Diagram ClockSpace.{v} where
  α := X.α
  pos := X.pos
  law := X.law.map (toClock X)
  prob := inferInstance
  N c := c.down.1.1
  B c := c.down.1.2
  clocks := by
    have mr : Measurable fun c : ClockSpace.{v} => c.down.1 :=
      measurable_subtypeVal.comp measurable_down
    refine marked_same X.clocks (measurable_fst.comp mr) (measurable_snd.comp mr)
      (ae_of_all _ fun c i => ?_) ⟨(clocks_measurable X).aemeasurable, mr.aemeasurable, ?_⟩
    · have h := c.down.2.1 i
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    · change _ = (X.law.map (toClock X)).map fun c => c.down.1
      rw [Measure.map_map mr (toClock_meas X)]
      exact Measure.map_congr ((toClock_eq X).mono fun ω h => h.symm)

lemma onClocks_speed : (onClocks X).speed = X.speed := Diagram.speed_same _ _ rfl

/-- What holds at almost every point of the clock space holds at the clocks of almost every record
that is full and has the law of a stored half. -/
theorem ae_records {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → RecordZ} (hg : Measurable g) (hl : μ.map g = X.law.map (stored X.N X.B))
    (hf : ∀ᵐ ω ∂μ, Full (g ω)) {p : ClockSpace.{v} → Prop}
    (hp : ∀ᵐ c ∂(onClocks X).law, p c) :
    ∀ᵐ ω ∂μ, ∃ c, p c ∧ stored (onClocks X).N (onClocks X).B c = g ω := by
  have mr : Measurable fun c : ClockSpace.{v} => c.down.1 :=
    measurable_subtypeVal.comp measurable_down
  have mb : Measurable fun x : RecordZ => (readCounts x, readBits x) :=
    Cell.readCounts_meas.prodMk Cell.readBits_meas
  obtain ⟨f, mf, ef⟩ := lift_clocks.{v} (mb.comp hg) (hf.mono fun ω h => (full_read h).1)
  have e : μ.map f = (onClocks X).law := by
    refine clock_ext ?_
    change _ = (X.law.map (toClock X)).map fun c => c.down.1
    rw [Measure.map_map mr mf, Measure.map_map mr (toClock_meas X),
      show μ.map ((fun c : ClockSpace.{v} => c.down.1) ∘ f) = _ from Measure.map_congr ef,
      ← Measure.map_map mb hg, hl, Measure.map_map mb (Cell.stored_meas X.clocks)]
    refine Measure.map_congr ?_
    filter_upwards [toClock_eq X, clocks_plenty X] with ω h h'
    change (readCounts (storeField (fieldOf (X.N ω) (X.B ω))),
      readBits (storeField (fieldOf (X.N ω) (X.B ω)))) = (toClock X ω).down.1
    rw [h, Cell.readCounts_store h'.1, Cell.readBits_eq h'.1 h'.2]
  have hq := ae_of_ae_map mf.aemeasurable (e.symm ▸ hp)
  filter_upwards [hq, ef, hf] with ω h₁ h₂ h₃
  refine ⟨f ω, h₁, ?_⟩
  change storeField (fieldOf (f ω).down.1.1 (f ω).down.1.2) = g ω
  rw [h₂]
  exact (full_read h₃).2.symm

end TetrominoDeposition.Mix.Shell
