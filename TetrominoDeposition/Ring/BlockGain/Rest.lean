/-
Le Chen. Duplicated against independent clocks in mean, for any real prices: SplitMean on the
whole ring with no fixed background. Book, Chapter 17 (L:rc-split on failure and on the outer
intervals).
-/
module

public import TetrominoDeposition.Ring.SplitMean.Target
public import TetrominoDeposition.Ring.Lift.Doubling

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring.BlockGain

open Graphical Lift ArcGain

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {K : Ω → Cell.Bits} {α : unitInterval}

/-- The independent paired word on the whole ring is the C_M word. -/
lemma paired_true (M : ℕ) [NeZero M] (n : Counts) (b : Cell.Bits) (T : Time) :
    pairedWord univ T [] n (fun _ => true) (rowsFor M true b) = word M n b T := by
  rw [batch_eq, private_batch]
  rfl

/-- The duplicated paired word on the whole ring is the doubled C_L word. -/
lemma paired_false {L : ℕ} [NeZero L] {n : Counts} (hn : regular n) (b : Cell.Bits)
    (T : Time) :
    pairedWord univ T [] n (fun _ => false) (rowsFor (2*L) false b) = doubled (word L n b T) := by
  rw [batch_eq, common_batch L hn]

/-- Duplicated clocks never beat independent clocks in mean, for any real
prices, and both priced maxima are integrable. -/
theorem dup_le_split.{u} (hS : SplitMean.{u}) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {K : Ω → Cell.Bits}
    (hm : MarkedClocks α P N K) {L : ℕ} [NeZero L] (hL : 6 ≤ L) (T : Time)
    (f g : Surface (2*L)) :
    Integrable (fun ω => top f g (doubled (word L (N ω) (K ω) T))) P ∧
    Integrable (fun ω => top f g (word (2*L) (N ω) (K ω) T)) P ∧
    ∫ ω, top f g (doubled (word L (N ω) (K ω) T)) ∂P ≤
      ∫ ω, top f g (word (2*L) (N ω) (K ω) T) ∂P := by
  have ho : fixedOutside (univ : Set (ZMod (2*L))) T [] := by simp [fixedOutside]
  have hp : permitted L (Cell.cellLaw α) ([] : List (Background (2*L))) none :=
    .inl ⟨by omega, rfl⟩
  have hs : channelProb false ≤ channelProb true := by simp [channelProb]
  have h := hS L (Cell.cellLaw α) T univ [] ho hp f g _ _ hs
    Ω P N _ _ (endpoint_inputs (2*L) false hm)
    Ω P N _ _ (endpoint_inputs (2*L) true hm)
  obtain ⟨-, hi, -, hi', hle⟩ := h
  have hreg : ∀ᵐ ω ∂P, regular (N ω) := by
    filter_upwards [(depth_and_good (Cell.cell_inputs hm).1).2] with ω hω
    exact hω.1
  have hfalse : (fun ω => top f g (pairedWord univ T [] (N ω) (fun _ => false)
      ((rowsFor (2*L) false ∘ K) ω))) =ᵐ[P]
      fun ω => top f g (doubled (word L (N ω) (K ω) T)) := by
    filter_upwards [hreg] with ω hω
    simp only [Function.comp, paired_false hω]
  have htrue : (fun ω => top f g (pairedWord univ T [] (N ω) (fun _ => true)
      ((rowsFor (2*L) true ∘ K) ω))) =
      fun ω => top f g (word (2*L) (N ω) (K ω) T) := by
    funext ω
    simp only [Function.comp, paired_true]
  refine ⟨hi.congr hfalse, htrue ▸ hi', ?_⟩
  rw [← integral_congr_ae hfalse, ← htrue]
  exact hle

end TetrominoDeposition.Ring.BlockGain
