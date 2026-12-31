/-
Le Chen. A failed guard is witnessed by two reachable scores on the past record. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.GridGuard
public import TetrominoDeposition.Ages.ReadScore
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {e : ℝ} {G : Finset ℝ}

lemma guard_reads (h : LineInput.{v}) (hk : X.KernelInput) (hg : ∀ p ∈ G, p ∈ Icc 0 e)
    (w V B : ℝ) (y : ℤ) : X.Reads (X.past e) {ω | X.Guard e w V B G y ω} := by
  let fail := {ω | ∃ s : G, ∃ t : {t : G // GridStep G s t}, ∃ z x : ℤ,
    (∃ b, X.HasScore (e-s) s w z y ω b ∧ True) ∧
    (∃ c, X.HasScore (e-t.val) (t.val-s) w x z ω c ∧ B < c - (t.val-s)*V)}
  have he : {ω | X.Guard e w V B G y ω} = failᶜ := by
    ext ω
    constructor
    · rintro hω ⟨s,t,z,x,⟨b,hb,_⟩,c,hc,hlt⟩
      exact hlt.not_ge (hω s t.val t.property z b hb x c hc)
    · intro hω s t hst z b hb x c hc
      exact le_of_not_gt fun hlt => hω
        ⟨⟨s,hst.left⟩,⟨⟨t,hst.right⟩,hst⟩,z,x,⟨b,hb,trivial⟩,c,hc,hlt⟩
  rw [he]
  apply Reads.compl
  unfold fail
  refine reads_exists fun s => reads_exists fun t => reads_exists fun z => reads_exists fun x => ?_
  have hs := hg s s.property
  have ht := hg t.val t.val.property
  have ha := X.past_sees h (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel e (s:ℝ)).le
  have hb := X.past_sees h (sub_nonneg.mpr ht.2) (sub_nonneg.mpr t.property.le)
    (show e - (t.val:ℝ) + (t.val-s) ≤ e by linarith only [hs.1])
  exact (ha.test hk (sub_nonneg.mpr hs.2) hs.1 w z y (fun _ => True)).inter
    (hb.test hk (sub_nonneg.mpr ht.2) (sub_nonneg.mpr t.property.le) w x z
      (fun c => B < c - (t.val-s)*V))

end TetrominoDeposition.Ages.Diagram
