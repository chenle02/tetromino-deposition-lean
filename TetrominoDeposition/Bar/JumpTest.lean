/-
Le Chen. The jump of the base total of the upright bar at a moving time is read by one
measurable function of the clocks and the time. Edge-first contact, as in T:sh-order. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Bar.JumpTarget
public import TetrominoDeposition.Bar.MovingTime
public import TetrominoDeposition.Bar.RingStep
public import TetrominoDeposition.Exchange.PriceIdentity.RelJumpModels

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Exchange.PriceSample (shiftArr)
open Exchange.PriceIdentity (gSup RelMeas RWbMeas relMeas_const)

section Models

variable {X : Type*} [MeasurableSpace X] {G : Set X} {F H : X → ℤ → WithBot ℝ}
  {lab : X → ℤ → Option Bool}

lemma model_launch (hF : ∀ y, Nonempty (RWbMeas G fun x => F x y)) (σ ρ : ℝ) (a y : ℤ) :
    Nonempty (RWbMeas G fun x => launchArr σ ρ a (F x) y) := by
  unfold launchArr
  split_ifs with h1 h2
  · exact ⟨(hF a).some.addW (RWbMeas.constW σ)⟩
  · exact ⟨(hF y).some.maxW ((hF a).some.addW (RWbMeas.constW ρ))⟩
  · exact hF y

lemma label_rel (hF : ∀ y, Nonempty (RWbMeas G fun x => F x y))
    (hL : ∀ y, RelMeas G fun x => lab x y = some true) (ρ : ℝ) (a y : ℤ) :
    RelMeas G fun x => launchLab ρ a (F x) (lab x) y = some true := by
  unfold launchLab
  split_ifs with h
  · have hlt := (hF y).some.ltRel ((hF a).some.addW (RWbMeas.constW ρ))
    refine ((hlt.and (hL a)).or (hlt.not.and (hL y))).congr fun x _ => ?_
    by_cases h1 : F x y < F x a + (ρ : WithBot ℝ) <;> simp [h1]
  · exact hL y

lemma model_total (hF : ∀ y, Nonempty (RWbMeas G fun x => F x y))
    (hL : ∀ y, RelMeas G fun x => lab x y = some true)
    (hH : ∀ y, Nonempty (RWbMeas G fun x => H x y)) (hfin : ∀ x ∈ G, {y | F x y ≠ ⊥}.Finite) :
    Nonempty (RWbMeas G fun x => gSup (shiftArr (F x) (lab x)) (H x)) :=
  ⟨Exchange.PriceIdentity.gSupRW
    (fun y => Exchange.PriceIdentity.RelJM.shiftArrRW (fun z => (hF z).some) hL y)
    (fun y => (hH y).some) fun x hx =>
      ⟨(finite_shift (lab := lab x) (hfin x hx)).toFinset,
        fun _ hy => (finite_shift (lab := lab x) (hfin x hx)).mem_toFinset.2 hy⟩⟩

end Models

theorem jumpTest : JumpTest := by
  intro hor l bp a
  set G : Set (Counts × Time) := {p | good p.1 ∧ 0 < p.2} with hG
  have hg : ∀ p ∈ G, good p.1 := fun p hp => hp.1
  have hA := model_dA (G := G) measurable_fst (measurable_const (a := edgeMarks)) measurable_snd
    hg hor l
  have hJ := model_dJ (G := G) measurable_fst (measurable_const (a := edgeMarks)) measurable_snd
    hg hor l
  have hF (y : ℤ) : Nonempty (RWbMeas G fun p => fArr p.1 edgeMarks p.2 hor l bp y) :=
    ⟨(hA y).some.maxW ((hJ y).some.addW (RWbMeas.constW bp))⟩
  have hL (y : ℤ) : RelMeas G fun p => labAt p.1 edgeMarks p.2 hor l bp y = some true :=
    (RWbMeas.labValTrueRel (hA y).some (hJ y).some bp).congr fun _ _ => Iff.rfl
  have hfin : ∀ p ∈ G, {y | fArr p.1 edgeMarks p.2 hor l bp y ≠ ⊥}.Finite :=
    fun p hp => finite_fArr hp.1
  have base := (model_total hF hL
    (model_hMax (G := G) measurable_fst (measurable_const (a := edgeMarks)) measurable_snd hg)
    hfin).some
  have first := (model_total (model_launch hF stay move a) (label_rel hF hL move a)
    (model_hOpen (G := G) measurable_fst measurable_snd fun p hp => hp)
    fun p hp => finite_launch _ _ _ (hfin p hp)).some
  refine ⟨fun p => base.valR p - first.valR p, base.val_meas.sub first.val_meas,
    fun n hn v hv _ => ?_⟩
  have hp : ((n, v) : Counts × Time) ∈ G := ⟨hn, hv⟩
  dsimp only
  rw [← base.val_eq _ hp, ← first.val_eq _ hp]
  rfl

end TetrominoDeposition.Bar
