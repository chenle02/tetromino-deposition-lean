/-
Le Chen. A measurable choice of two starts, with a winning diagonal fallback. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.RecordPairEvent

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {r : ℝ}

/-- The fallback is allowed only when no qualifying pair is available.
The two choices depend on the same finite clock record. -/
lemma record_pair (hk : X.KernelInput) (hr : 0 ≤ r) (c C u D w : ℝ) :
    ∃ L R : ClockField → ℤ, Measurable L ∧ Measurable R ∧
      let U := L ∘ X.record r
      let V := R ∘ X.record r
      (∀ᵐ ω ∂X.law, (U ω = V ω ∧ X.HasScore 0 r u (U ω) 0 ω (X.score 0 r u 0 ω)) ∨
        X.StartPair c C u r D w (U ω) (V ω) ω) ∧
      (∀ᵐ ω ∂X.law, ω ∈ X.pairEvent c C u r D w ↔ X.StartPair c C u r D w (U ω) (V ω) ω) := by
  let A := fun p : ℤ × ℤ => {ω | X.StartPair c C u r D w p.1 p.2 ω ∨
    (ω ∉ X.pairEvent c C u r D w ∧ X.HasScore 0 r u p.1 0 ω (X.score 0 r u 0 ω) ∧ p.1 = p.2)}
  have ha (p : ℤ × ℤ) : X.Reads (X.record r) (A p) :=
    (startPair_reads hk hr c C u D w p.1 p.2).union
      ((pairEvent_reads hk hr c C u D w).compl.inter
        ((record_winner_reads hk hr u p.1).restrict (p.1 = p.2)))
  obtain ⟨f,hf,hs⟩ := reads_choose ha
  have hchoice : ∀ᵐ ω ∂X.law, ω ∈ A (f (X.record r ω)) := by
    filter_upwards [hk.1,hs] with ω hω h
    apply h
    by_cases he : ω ∈ X.pairEvent c C u r D w
    · obtain ⟨x,y,hp⟩ := he
      exact ⟨(x,y),.inl hp⟩
    · obtain ⟨x,hx⟩ := score_winner hω.1 hω.2 0 r u 0
      exact ⟨(x,x),.inr ⟨he,hx,rfl⟩⟩
  refine ⟨fun a => (f a).1,fun a => (f a).2,hf.fst,hf.snd,?_,?_⟩
  · filter_upwards [hchoice] with ω hω
    rcases hω with h | ⟨_,h,he⟩
    · exact .inr h
    · exact .inl ⟨he,h⟩
  · filter_upwards [hchoice] with ω hω
    constructor
    · intro he
      rcases hω with h | ⟨h,_,_⟩
      · exact h
      · exact (h he).elim
    · intro hp
      exact ⟨_,_,hp⟩

lemma record_pair_mass {c C u D w b : ℝ} (hk : X.KernelInput) (hr : 0 ≤ r)
    (hb : b ≤ X.law.real (X.pairEvent c C u r D w)) :
    ∃ L R : ClockField → ℤ, Measurable L ∧ Measurable R ∧
      let U := L ∘ X.record r
      let V := R ∘ X.record r
      (∀ᵐ ω ∂X.law, (U ω = V ω ∧ X.HasScore 0 r u (U ω) 0 ω (X.score 0 r u 0 ω)) ∨
        X.StartPair c C u r D w (U ω) (V ω) ω) ∧
      b ≤ X.law.real {ω | X.StartPair c C u r D w (U ω) (V ω) ω} := by
  obtain ⟨L,R,hL,hR,h,he⟩ := record_pair hk hr c C u D w
  refine ⟨L,R,hL,hR,h,?_⟩
  have he' : X.pairEvent c C u r D w =ᵐ[X.law]
      {ω | X.StartPair c C u r D w ((L ∘ X.record r) ω) ((R ∘ X.record r) ω) ω} := he
  exact hb.trans_eq (congrArg ENNReal.toReal (measure_congr he'))

end TetrominoDeposition.Ages.Diagram
