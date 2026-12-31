/-
Le Chen. A common law and a single test for all confined connections. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConfinedLaw.Relabel
public import TetrominoDeposition.Ring.Confined.Closure
public import TetrominoDeposition.Cell.Field

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Ring.Confined

open Graphical Lift

variable {L : ℕ} [NeZero L] {a d : ℤ} {s t : Time}

lemma localData_meas (J : Set ℤ) (s t : Time) (e : ℤ → ℤ) :
    Measurable (fun p : Counts × Cell.Bits => localData J s t e p.1 p.2) := by
  classical
  have hm : Measurable (fun p : Counts × Cell.Bits =>
      fun z : Cell.Tag => Cell.fieldOf p.1 p.2 (e z.1,z.2)) :=
    Measurable.of_eval fun z => (measurable_pi_apply (e z.1)).comp (Cell.stream_measurable z.2)
  exact (Cell.region_meas (fun p => if p.1 ∈ J then Ioc s t else ∅)).comp hm

private lemma observation_law {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure S} {Q : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {N : S → Counts} {B : S → Cell.Bits} {M : T → Counts} {D : T → Cell.Bits}
    {α : unitInterval} (hn : MarkedClocks α P N B) (hm : MarkedClocks α Q M D)
    {f : Counts × Cell.Bits → Cell.Observation → ℕ} (hf : Measurable f) :
    let X := fun ω => f (N ω,B ω)
    let Y := fun ω => f (M ω,D ω)
    Measurable X ∧ Measurable Y ∧ IdentDistrib X Y P Q :=
  ⟨hf.comp (hn.1.1.prodMk hn.2.1),hf.comp (hm.1.1.prodMk hm.2.1),
    (Cell.input_law hn hm).comp hf⟩

lemma localData_law (hinj : InjOn (fun z : ℤ => (z : ZMod L)) (Icc a d)) (s t : Time)
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure S} {Q : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {N : S → Counts} {B : S → Cell.Bits} {M : T → Counts} {D : T → Cell.Bits}
    {α : unitInterval} (hn : MarkedClocks α P N B) (hm : MarkedClocks α Q M D) :
    let X := fun ω => localData (Icc a d) s t id (N ω) (B ω)
    let Y := fun ω => localData (Icc a d) s t (rep L) (M ω) (D ω)
    Measurable X ∧ Measurable Y ∧ IdentDistrib X Y P Q := by
  intro X Y
  obtain ⟨σ,he⟩ := rep_permutation hinj
  have eq : Y = fun ω => localData (Icc a d) s t id (reCounts σ (M ω)) (reBits σ (D ω)) :=
    funext fun ω => localData_relabel he s t (M ω) (D ω)
  rw [eq]
  exact observation_law hn (relabel_inputs σ hm) (localData_meas (Icc a d) s t id)

lemma joins_congr {I J : Set ℤ} {h : ℝ} {R U : ℤ → ℤ → ℤ → Set ℤ → Prop}
    (he : ∀ x y q V, V ⊆ J → (R x y q V ↔ U x y q V)) :
    joins I J h R ↔ joins I J h U := by
  constructor
  · intro H x hx y hy
    obtain ⟨q,V,hV,hq,hr⟩ := H x hx y hy
    exact ⟨q,V,hV,hq,(he x y q V hV).mp hr⟩
  · intro H x hx y hy
    obtain ⟨q,V,hV,hq,hu⟩ := H x hx y hy
    exact ⟨q,V,hV,hq,(he x y q V hV).mpr hu⟩

lemma transfer_event {I : Set ℤ} {h : ℝ} {E : Set (Cell.Observation → ℕ)}
    (hst : s ≤ t) (hL : 3 ≤ L) (hinj : InjOn (fun z : ℤ => (z : ZMod L)) (Icc a d))
    (he : ∀ n b, regular n → (localData (Icc a d) s t id n b ∈ E ↔
      joins I (Icc a d) h (traceLine n b s (Ioc s t)))) (m : Counts) (r : Cell.Bits)
    (hm : regular m) :
    let w := (word L m r t).drop (total (sites L m) s)
    (localData (Icc a d) s t (rep L) m r ∈ E ↔ joins I (Icc a d) h (traceRing w)) ∧
    (localData (Icc a d) s t (rep L) m r ∈ E ↔ joins I (Icc a d) h (traceRing (doubled w))) := by
  intro w
  obtain ⟨σ,hσ⟩ := rep_permutation hinj
  have hn := reCounts_regular σ hm
  have same : ∀ z ∈ Icc a d, SameSite L m r (reCounts σ m) (reBits σ r) z := by
    intro z hz
    simp only [SameSite,reCounts,reBits,comp_apply,hσ z hz,and_self,implies_true]
  have htr := confinedTransfer L hL m (reCounts σ m) r (reBits σ r) hm hn a d hinj same s t hst
  have hl := he _ (reBits σ r) hn
  rw [localData_relabel hσ s t m r]
  exact ⟨hl.trans (joins_congr fun x y q V hV => (htr x y q V hV).1),
    hl.trans (joins_congr fun x y q V hV => (htr x y q V hV).2)⟩

end TetrominoDeposition.Ring.Confined
