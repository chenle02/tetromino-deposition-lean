/-
Le Chen. A maximizing site chosen from a prescribed clock record. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RecordPairChoice

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {Y : Ω → ClockField} {a p : ℝ}

lemma Sees.score_le (hs : X.Sees Y a p) (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (u : ℝ) (y : ℤ) (z : ℝ) :
    X.Reads Y {ω | X.score a p u y ω ≤ z} := by
  have ht := hs.score hk ha hp u y (fun b => z < b) (fun _ _ h h' => h'.trans_le h)
  exact ht.compl.congr (Eventually.of_forall fun ω =>
    (not_lt : (¬ z < X.score a p u y ω) ↔ X.score a p u y ω ≤ z).symm)

lemma Sees.winner (hs : X.Sees Y a p) (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (u : ℝ) (y x : ℤ) :
    X.Reads Y {ω | X.HasScore a p u x y ω (X.score a p u y ω)} := by
  let v (k : ℤ) := X.d*k - X.drift*p + u*((x:ℝ)-y)
  have ht : X.Reads Y {ω | ∃ k : ℤ,
      X.slabWeight a p x y ω = ↑k ∧ X.score a p u y ω ≤ v k} :=
    reads_exists fun k => (hs.weight hk ha hp x y k).inter (hs.score_le hk ha hp u y (v k))
  refine ht.congr ?_
  filter_upwards [hk.1] with ω hω
  constructor
  · rintro ⟨k,hk',he⟩
    exact ⟨k,hk',he.le⟩
  · rintro ⟨k,hk',he⟩
    have hx : X.HasScore a p u x y ω (v k) := ⟨k,hk',rfl⟩
    rw [le_antisymm he (hx.le_score hω.1 hω.2)]
    exact hx

/-- The same selection works for all later threshold tests, including ties. -/
lemma Sees.choose_winner (hs : X.Sees Y a p) (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (u : ℝ) (y : ℤ) :
    ∃ Z : Ω → ℤ, (∀ᵐ ω ∂X.law, X.HasScore a p u (Z ω) y ω (X.score a p u y ω)) ∧
      ∀ i : ℤ, X.Reads Y {ω | Z ω = i} := by
  obtain ⟨f,hf,hw⟩ := reads_choose (hs.winner hk ha hp u y)
  refine ⟨f ∘ Y,?_,fun i => ⟨_,hf (measurableSet_singleton i),Eventually.of_forall fun _ => Iff.rfl⟩⟩
  filter_upwards [hk.1,hw] with ω hω h
  exact h (score_winner hω.1 hω.2 a p u y)

end TetrominoDeposition.Ages.Diagram
