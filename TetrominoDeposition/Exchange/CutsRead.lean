/-
Le Chen. Count moments. A measurable event on the clocks which contains the counted pairs
at one origin. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.CutsLocal
public import TetrominoDeposition.Shells.Count.ReadEvidence
public import TetrominoDeposition.Shells.Count.Bound

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Classical

namespace TetrominoDeposition.Exchange.Moments

open Shells Shells.Count
open Cell (AxisZ)
open Graphical (test_exists test_const)

/-- A pair of finite lists, for the two paths. -/
structure Lists where
  size : Bool → ℕ
  site : ∀ j, Fin (size j) → ℤ
  offer : ∀ j, Fin (size j) → ℝ

/-- The best offers at the starts and no price at the other end. -/
def Lists.rewards (L : Lists) : Rewards := fun j => (top (L.site j) (L.offer j),fun _ => ↑(0:ℝ))

/-- The same rewards on a space with no further data. -/
def Lists.read.{u} (L : Lists) : AxisZ × PUnit.{u+1} → Rewards := fun _ => L.rewards

lemma Lists.read_meas.{u} (L : Lists) : MeasurableRewards (Lists.read.{u} L) := by
  refine fun j => ⟨fun i => ⟨?_,?_⟩,fun i => ⟨?_,?_⟩⟩
  · change MeasurableSet {_w : AxisZ × PUnit.{u+1} | top (L.site j) (L.offer j) i = ⊥}
    exact MeasurableSet.const _
  · change Measurable fun _w : AxisZ × PUnit.{u+1} => WithBot.unbotD 0 (top (L.site j) (L.offer j) i)
    exact measurable_const
  · change MeasurableSet {_w : AxisZ × PUnit.{u+1} | (↑(0:ℝ) : WithBot ℝ) = ⊥}
    exact MeasurableSet.const _
  · change Measurable fun _w : AxisZ × PUnit.{u+1} => WithBot.unbotD 0 (↑(0:ℝ) : WithBot ℝ)
    exact measurable_const

/-- Two near maximal paths, disjoint up to time t, both near x at time t. -/
def MetAt (N β ℓ t : ℝ) (x : ℤ) (L : Lists) (X : AxisZ) : Prop :=
  ∃ q : Bool → History, Early t (q false) (q true) ∧
    ∀ j, Contender (whole N X) (price L.rewards j) β (q j) ∧ Narrow 0 1 ℓ (t,(x:ℝ)) (q j)

/-- Such a pair at some rational time in [i,i+1). -/
def Met (N β ℓ : ℝ) (i x : ℤ) (L : Lists) (X : AxisZ) : Prop :=
  ∃ t : ℚ, ((t:ℝ) ∈ Ico (i:ℝ) (i+1) ∧ (t:ℝ) ≤ N) ∧ MetAt N β ℓ t x L X

/-- Read by a measurable set on regular clocks. -/
lemma met_reads (N β ℓ : ℝ) (i x : ℤ) (L : Lists) : ∃ H : Set AxisZ, MeasurableSet H ∧
    ∀ X, RegularAxis X → (X ∈ H ↔ Met N β ℓ i x L X) := by
  let H (t : ℚ) : Set (AxisZ × PUnit.{1}) :=
    pairSet N t β (Lists.read.{0} L) (narrowSet N 0 1 ℓ ((t:ℝ),(x:ℝ)))
  have hH (t : ℚ) : MeasurableSet (H t) :=
    pairSet_meas (Lists.read_meas.{0} L) _ _ _ fun k => narrowSet_meas N 0 1 ℓ _ k
  refine ⟨{X | ∃ t : ℚ, ((t:ℝ) ∈ Ico (i:ℝ) (i+1) ∧ (t:ℝ) ≤ N) ∧ (X,PUnit.unit.{1}) ∈ H t},
    test_exists fun t => (MeasurableSet.const _).inter
      ((hH t).preimage (measurable_id.prodMk measurable_const)),fun X hX => ?_⟩
  refine exists_congr fun t => and_congr_right fun _ => ?_
  exact pairSet_iff (w := (X,PUnit.unit.{1})) (P := fun _ => Narrow 0 1 ℓ ((t:ℝ),(x:ℝ))) hX
    fun _ hi => narrowSet_iff hX hi

lemma evidence_reads (hc : ∀ X, RegularAxis X → Cutting X) (v N r b w C : ℝ) (z : Centre)
    (L : Lists) : ∃ E : Set AxisZ, MeasurableSet E ∧
      ∀ X, RegularAxis X → (X ∈ E ↔ Evidence v N r b w C z X L.rewards) := by
  obtain ⟨E,hE⟩ := reads_evidence (Lists.read_meas.{0} L) hc v N r b w C
  exact ⟨{X | (X,PUnit.unit.{1}) ∈ E z},(hE z).1.preimage (measurable_id.prodMk measurable_const),
    fun X hX => (hE z).2 (X,PUnit.unit.{1}) hX⟩

/-- Too few scales of J with evidence. -/
def Few (J : Finset ℕ) (m : ℕ) (A : ℕ → Prop) : Prop := (J.filter A).card < m

lemma few_reads {S : Type*} [MeasurableSpace S] (J : Finset ℕ) (m : ℕ) {E : ℕ → Set S}
    (hE : ∀ j ∈ J, MeasurableSet (E j)) :
    MeasurableSet {s | Few J m fun j => s ∈ E j} := by
  have h : {s | Few J m fun j => s ∈ E j} =
      ⋃ T ∈ (J.powerset.filter fun T => T.card < m : Finset (Finset ℕ)),
        ⋂ j ∈ J, {s | s ∈ E j ↔ j ∈ T} := by
    ext s
    simp only [mem_iUnion,mem_iInter,mem_ofPred_eq,Finset.mem_filter,Finset.mem_powerset,Few,
      exists_prop]
    constructor
    · intro hs
      exact ⟨J.filter fun j => s ∈ E j,⟨Finset.filter_subset _ _,hs⟩,fun j hj => by simp [hj]⟩
    · rintro ⟨T,⟨hT,hm⟩,h⟩
      have : (J.filter fun j => s ∈ E j) = T := by
        ext j
        rw [Finset.mem_filter]
        exact ⟨fun k => (h j k.1).mp k.2,fun k => ⟨hT k,(h j (hT k)).mpr k⟩⟩
      rw [this]
      exact hm
  rw [h]
  refine Finset.measurableSet_biUnion _ fun T _ => Finset.measurableSet_biInter _ fun j hj => ?_
  by_cases hT : j ∈ T
  · simp only [hT,iff_true]
    exact hE j hj
  · simp only [hT,iff_false]
    exact (hE j hj).compl

end TetrominoDeposition.Exchange.Moments
