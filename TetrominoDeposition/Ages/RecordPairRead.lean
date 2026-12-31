/-
Le Chen. Reading a prescribed start and its loss from the finite record. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RecordPairChoice

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {r : ℝ}

lemma record_aemeasurable (hk : X.KernelInput) (hr : 0 ≤ r) :
    AEMeasurable (X.record r) X.law :=
  (hk.2.1 0 le_rfl r hr 0).aemeasurable_snd

/-- Both colour counts start at zero, so recording and restarting at zero agree. -/
lemma record_sees (hk : X.KernelInput) (r : ℝ) : X.Sees (X.record r) 0 r := by
  refine ⟨id,measurable_id,?_⟩
  filter_upwards [hk.1] with ω hω
  funext i t
  have ht : X.physical 0 = 0 := by simp [physical]
  have hz : fieldOf (X.N ω) (X.B ω) i 0 = 0 :=
    (((decomposition _ hω.1.1 (X.B ω)).2 i.2).1 i.1).1
  let f := fieldOf (X.N ω) (X.B ω) i
  change f (X.physical 0 + min t (X.physical r)) - f (X.physical 0) = f (min t (X.physical r))
  change f 0 = 0 at hz
  rw [ht,zero_add,hz,Nat.sub_zero]

lemma record_loss_reads (hk : X.KernelInput) (hr : 0 ≤ r) (u A : ℝ) (x : ℤ) :
    X.Reads (X.record r) {ω | ∃ q, X.HasScore 0 r u x 0 ω q ∧ X.score 0 r u 0 ω - A ≤ q} := by
  let v := fun k : ℤ => X.d*k - X.drift*r + u*((x : ℝ)-((0 : ℤ) : ℝ))
  have hs := record_sees hk r
  have ht (k : ℤ) : X.Reads (X.record r) {ω | X.score 0 r u 0 ω - A ≤ v k} := by
    have h := hs.score hk le_rfl hr u 0 (fun b => v k < b - A)
      (fun _ _ h₁ h₂ => h₂.trans_le (sub_le_sub h₁ le_rfl))
    exact h.compl.congr (Eventually.of_forall fun ω =>
      (not_lt : (¬ v k < X.score 0 r u 0 ω - A) ↔ X.score 0 r u 0 ω - A ≤ v k).symm)
  have hm : X.Reads (X.record r) {ω | ∃ k : ℤ,
      X.slabWeight 0 r x 0 ω = ↑k ∧ X.score 0 r u 0 ω - A ≤ v k} :=
    reads_exists fun k => (hs.weight hk le_rfl hr x 0 k).inter (ht k)
  refine hm.congr (Eventually.of_forall fun ω => ?_)
  constructor
  · rintro ⟨_,⟨k,hk',rfl⟩,h⟩
    exact ⟨k,hk',h⟩
  · rintro ⟨k,hk',h⟩
    exact ⟨_,⟨k,hk',rfl⟩,h⟩

lemma record_winner_reads (hk : X.KernelInput) (hr : 0 ≤ r) (u : ℝ) (x : ℤ) :
    X.Reads (X.record r) {ω | X.HasScore 0 r u x 0 ω (X.score 0 r u 0 ω)} := by
  refine (record_loss_reads hk hr u 0 x).congr ?_
  filter_upwards [hk.1] with ω hω
  constructor
  · intro hx
    exact ⟨_,hx,(sub_zero _).le⟩
  · rintro ⟨q,hq,hb⟩
    rw [sub_zero] at hb
    rw [le_antisymm hb (hq.le_score hω.1 hω.2)]
    exact hq

end TetrominoDeposition.Ages.Diagram
