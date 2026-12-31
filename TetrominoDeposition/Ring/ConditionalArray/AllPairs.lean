/-
Le Chen. Simultaneous connections over each half-to-full window. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.PairEvent
public import TetrominoDeposition.Ring.ConditionalArray.WholeTail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Passages

open Graphical Lift Confined Box Returns

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval} {L : ℕ} [NeZero L]
  {B : ℝ → ℝ} {v K p A D r T t₀ a b R F c : ℝ} {s t : Time} {j : ℕ}

lemma all_pairs.{u} (ha : 0 < (α:ℝ)) (hr : firstRatios B t₀ a R) (hb : 0 < b)
    (hb' : b < 1/2) (hub : ∀ s t, t₀ ≤ s → s ≤ t → B t / B s ≤ R * (t/s)^b)
    (hK : 1 ≤ K) (hp : 1 ≤ p) (hF : 0 < F) (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    ∃ (L₀ : ℕ) (H : ℝ), 6 ≤ L₀ ∧ 0 < H ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M) 0
        fullPenalty P N M v B t₀ F c →
        ∀ (L : ℕ) [NeZero L], L₀ ≤ L → joinThree P N M L B v K p →
        ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L:ℝ) → ∀ s t : Time, s ≤ t →
          T/2 ≤ (t:ℝ)-s → (t:ℝ)-s ≤ T →
          let W := fun ω => sliceWord L (N ω) (M ω) s t
          let G := {ω | allPairs (W ω) (v*((t:ℝ)-s)) (H*B T)}
          let U := {ω | allPairs (doubled (W ω)) (v*((t:ℝ)-s)) (H*B T)}
          MeasurableSet G ∧ MeasurableSet U ∧ 1 - ε ≤ P.real G ∧ 1 - ε ≤ P.real U := by
  obtain ⟨D,G,J,hD,hG,htail⟩ :=
    whole_tail.{u} ha hr hK hp hF hc (le_refl (Real.log 16))
  obtain ⟨i,hi,hupper⟩ := ((eventually_ge_atTop J).and
    (pay_tail hG (Real.log_pos (by norm_num : (1:ℝ) < 16)) (half_pos he))).exists
  obtain ⟨j,y,hy,ht,hk,hg,hrat,hlower⟩ :=
    choose_level (t₀:=t₀) hK hp hr.2.2.1 hr.2.1 hb' (half_pos he)
  obtain ⟨L₀,h₀,hcut⟩ := width_cutoff hr j
  let H := max (D*4^i) ((2:ℝ)^j)
  have hH : 0 < H := lt_max_of_lt_left (by positivity)
  refine ⟨L₀,H,h₀,hH,?_⟩
  intro Ω _ P _ N M hm v hpen L _ hL hj T hT hA s t hst hs hs'
  have hL' : 3 ≤ L := by omega
  have hB := hr.2.2.2.1 T hT
  have hu := (htail Ω P N M hm hpen L hL' hj T hT hA s t hst hs' i hi).trans hupper
  obtain ⟨hl,ht'⟩ := hcut L hL T hT hA
  have hlo := (connections hm hj hr hb hub hK hp hT hA hst hs hs' hy ht hk hg hrat hl ht').trans hlower
  refine pair_event hm hL' s t (by positivity) ?_ ?_ hu hlo
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hB.le
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hB.le

end TetrominoDeposition.Ring.Passages
