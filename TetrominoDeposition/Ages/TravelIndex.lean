/-
Le Chen. A chosen displacement and its integer passage weight on a fresh slab. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.SteerChoice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {a r k K u D w : ℝ} {f : ClockField → ℤ}

def travelValue (X : Diagram Ω) (u r : ℝ) (i : ℤ × ℤ) : ℝ :=
  X.d*i.2 - X.drift*r + u*(i.1:ℝ)

/-- Transport reachability of the selection along with the clock record. -/
lemma travel_weight (hk : X.KernelInput) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hf : Measurable f) (hg : X.GoodStart k K u r D w (f ∘ X.record r)) :
    ∀ᵐ ω ∂X.law, ∃ j : ℤ, X.slabWeight a r (X.chosen f a r ω) 0 ω = ↑j := by
  obtain ⟨U,hU,he,he'⟩ := paired_test hk ha hr u f hf 0 (fun _ => True)
  have hu : ∀ᵐ ω ∂X.law, X.record r ω ∈ U := by
    filter_upwards [initial_record hk r,he',hg.2.1] with ω hω he₀ hq
    obtain ⟨q,hq⟩ := hq
    rw [← hω]
    refine he₀.mp ⟨q,?_,trivial⟩
    rw [hω]
    exact hq
  have hv := (hk.2.1 a ha r hr 0).symm.ae_mem_snd hU hu
  filter_upwards [he,hv] with ω hω hh
  obtain ⟨_,⟨j,hj,_⟩,_⟩ := hω.mpr hh
  rw [add_zero] at hj
  exact ⟨j,hj⟩

/-- The two integer coordinates let the next cut condition on countably
many choices. The default weight only applies on the exceptional set. -/
lemma travel_index (h : LineInput.{v}) (hk : X.KernelInput) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hf : Measurable f) (hg : X.GoodStart k K u r D w (f ∘ X.record r)) :
    ∃ I : Ω → ℤ × ℤ, AEMeasurable I X.law ∧
      (∀ i, X.Reads (X.future a) {ω | I ω = i}) ∧
      (∀ᵐ ω ∂X.law, (I ω).1 = X.chosen f a r ω ∧
        X.HasScore a r u (I ω).1 0 ω (X.travelValue u r (I ω))) := by
  let I (ω : Ω) := (X.chosen f a r ω,
    WithBot.unbotD 0 (X.slabWeight a r (X.chosen f a r ω) 0 ω))
  have hw : ∀ᵐ ω ∂X.law, X.slabWeight a r (I ω).1 0 ω = ↑(I ω).2 := by
    filter_upwards [travel_weight hk ha hr hf hg] with ω hω
    obtain ⟨j,hj⟩ := hω
    simp only [I,hj,WithBot.unbotD_coe]
  have hm (i : ℤ × ℤ) : X.Reads (X.future a) {ω | I ω = i} := by
    have hs := (X.future_sees h hk ha le_rfl r).weight hk ha hr i.1 0 i.2
    refine ((chosen_reads h hk ha hf r i.1).inter hs).congr ?_
    filter_upwards [hw] with ω hω
    change I ω = i ↔ (I ω).1 = i.1 ∧ X.slabWeight a r i.1 0 ω = ↑i.2
    constructor
    · intro he
      rw [← he]
      exact ⟨rfl,hω⟩
    · rintro ⟨h₁,h₂⟩
      rw [← h₁,hω] at h₂
      exact Prod.ext h₁ (WithBot.coe_inj.mp h₂)
  refine ⟨I, aemeasurable_to_countable' (fun i => (hm i).nullSet (X.clock_cut h a).2.1), hm, ?_⟩
  filter_upwards [hw] with ω hω
  exact ⟨rfl, (I ω).2, hω, by rw [travelValue, Int.cast_zero, sub_zero]⟩

end TetrominoDeposition.Ages.Diagram
