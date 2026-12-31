/-
Le Chen. Measurable tests on a restricted passage or its maximum. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ClockCut
public import TetrominoDeposition.Ages.SlabSuffix

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

open Cell

variable {Y : Ω → ClockField} {a p : ℝ}

lemma Sees.weight (hs : X.Sees Y a p) (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (x y k : ℤ) : X.Reads Y {ω | X.slabWeight a p x y ω = ↑k} := by
  obtain ⟨f,hf,he⟩ := hs
  obtain ⟨R,hm,hr⟩ := hk.2.2.1 p hp
  refine ⟨_,hf (hm x y k),?_⟩
  filter_upwards [he,hr a ha 0] with ω he' hh
  change X.slabWeight a p x y ω = ↑k ↔ R (f (Y ω)) x y k
  change X.piece a p ω = f (Y ω) at he'
  rw [← he']
  simpa only [add_zero] using (hh x y k).symm

lemma Sees.test (hs : X.Sees Y a p) (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (w : ℝ) (x y : ℤ) (P : ℝ → Prop) :
    X.Reads Y {ω | ∃ b, X.HasScore a p w x y ω b ∧ P b} := by
  let v := fun k : ℤ => X.d * k - X.drift * p + w * ((x:ℝ) - y)
  have ht : X.Reads Y {ω | ∃ k : ℤ, X.slabWeight a p x y ω = ↑k ∧ P (v k)} :=
    reads_exists fun k => (hs.weight hk ha hp x y k).restrict _
  refine ht.congr (Eventually.of_forall fun ω => ?_)
  constructor
  · rintro ⟨_,⟨k,hk',rfl⟩,hv⟩
    exact ⟨k,hk',hv⟩
  · rintro ⟨k,hk',hv⟩
    exact ⟨_,⟨k,hk',rfl⟩,hv⟩

lemma Sees.score (hs : X.Sees Y a p) (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (w : ℝ) (y : ℤ) (P : ℝ → Prop) (hm : ∀ b c, b ≤ c → P b → P c) :
    X.Reads Y {ω | P (X.score a p w y ω)} := by
  have ht := reads_exists (P := fun x ω => ∃ b, X.HasScore a p w x y ω b ∧ P b)
    fun x => hs.test hk ha hp w x y P
  refine ht.congr ?_
  filter_upwards [hk.1] with ω hω
  constructor
  · intro h
    obtain ⟨x,hx⟩ := score_winner hω.1 hω.2 a p w y
    exact ⟨x,_,hx,h⟩
  · rintro ⟨_,_,hb,h⟩
    exact hm _ _ (hb.le_score hω.1 hω.2) h

end Diagram

end TetrominoDeposition.Ages
