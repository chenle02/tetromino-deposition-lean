/- Regularity for the upright bar. The count argument works in every universe. The meeting events
use the insertion theorem. -/
module

public import TetrominoDeposition.Bar.InsertProofMeas
public import TetrominoDeposition.Bar.SampleMeasTarget

@[expose] public section
noncomputable section

open MeasureTheory
namespace TetrominoDeposition.Bar

open Graphical Cell

universe u

/-- `InsertMeas` makes the count of the two insertions measurable, at any horizon. -/
private lemma count_meas (hi : InsertMeas.{u}) {Ω : Type u} [MeasurableSpace Ω] (N : Ω → Counts)
    (S : Set Ω) (hN : Measurable N) (hS : MeasurableSet S) (hg : ∀ ω ∈ S, good (N ω))
    (H : ℝ) (l : Ordered.Offers) (f : Exchange.Cut → Ω → ℝ)
    (h1 : ∀ o, ∀ ω ∈ S, f o ω = meetCount (N ω) H.toNNReal H l o)
    (h0 : ∀ o, ∀ ω ∉ S, f o ω = 0) : Measurable (Function.uncurry f) := by
  have hN' : Measurable fun x : Exchange.Cut × Ω => N x.2 :=
    Measurable.comp (g := N) hN measurable_snd
  have hS' : MeasurableSet (Prod.snd ⁻¹' S : Set (Exchange.Cut × Ω)) := measurable_snd hS
  have hg' : ∀ x ∈ (Prod.snd ⁻¹' S : Set (Exchange.Cut × Ω)), good (N x.2) := fun x hx => hg x.2 hx
  have key := fun z hz => hi (Exchange.Cut × Ω) (fun x => N x.2) (Prod.snd ⁻¹' S) Prod.fst z
    hN' hS' hg' measurable_fst hz H.toNNReal H l
  have a := key (fun x => x.1.2) (measurable_snd.comp measurable_fst)
  have b := key (fun x => x.1.2 + 1) ((measurable_snd.comp measurable_fst).add_const 1)
  have c : Measurable fun _ : Exchange.Cut × Ω => (1 : ℝ) := measurable_const
  convert (c.indicator a).add (c.indicator b) using 1
  funext ⟨o, ω⟩
  by_cases h : ω ∈ S
  · by_cases k1 : insEvent (N ω) H.toNNReal H l o o.2 <;>
      by_cases k2 : insEvent (N ω) H.toNNReal H l o (o.2 + 1) <;>
      simp [h1 o ω h, meetCount, Set.indicator, h, k1, k2]
  · simp [h0 o ω h, Set.indicator, h]

/-- With `FamilyPrice` (unit 7) and `FamilyMeas` (unit 6) it gives `BarRegular`. -/
theorem barRegular (hc : CutScoresMeas.{u}) (hp : FamilyPrice.{u}) (hm : FamilyMeas.{u}) :
    BarRegular.{u} := by
  intro Ω _ P _ N W ζ g good hN hG n l
  obtain ⟨p1, p2, -, p4⟩ := hp Ω P N W ζ g good hN hG n l
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hm Ω P N W ζ g good hN hG n l
  exact ⟨p1, p2, count_meas (insertMeas hc) N good hN.1 hG.1 hG.2.2.1 ((n : ℝ) ^ (1 + ζ)) l _
      (fun o ω h => ite_eq_left h) (fun o ω h => ite_eq_right h), m1, m2, m3, m4, m5,
    fun L o ω h => (p4 L h o ω).1, fun L o ω h => (p4 L h o ω).2.1,
    fun L o ω h => (p4 L h o ω).2.2, m6⟩

end TetrominoDeposition.Bar
