/-
Le Chen. Two-sum form of the meeting integral over cuts as sums over integer
sites of integrated insertion-event probabilities.
-/
module

public import TetrominoDeposition.Exchange.PriceIdentity.MeetingLintegral
public import TetrominoDeposition.Exchange.PriceIdentity.MeetingEvents

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

def insEv0 {Ω : Type*} (Nc : Ω → Counts) (Bc : Ω → Bits) (zeta : ℝ) (gs : Set Ω)
    (n : ℕ) (l : Ordered.Offers) (t : ℝ) (z : ℤ) : Set Ω :=
  {ω | ω ∈ gs ∧ PriceSample.insEvent (Nc ω) (Bc ω) (((n : ℝ) ^ (1 + zeta)).toNNReal)
    ((n : ℝ) ^ (1 + zeta)) l (t, z) z}

def insEv1 {Ω : Type*} (Nc : Ω → Counts) (Bc : Ω → Bits) (zeta : ℝ) (gs : Set Ω)
    (n : ℕ) (l : Ordered.Offers) (t : ℝ) (z : ℤ) : Set Ω :=
  {ω | ω ∈ gs ∧ PriceSample.insEvent (Nc ω) (Bc ω) (((n : ℝ) ^ (1 + zeta)).toNNReal)
    ((n : ℝ) ^ (1 + zeta)) l (t, z) (z + 1)}

lemma meeting_lhs_two_sums {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
    {W : ℕ → ℝ} {ζ g : ℝ} {good : Set Ω} (n : ℕ) (l : Ordered.Offers)
    (hmeas : Measurable (Function.uncurry ((priceFamily N B (α : ℝ) W ζ g good).sample n l).meeting))
    (hE0 : ∀ z : ℤ, MeasurableSet {q : ℝ × Ω |
      q.2 ∈ good ∧ PriceSample.insEvent (N q.2) (B q.2) (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ))
        l (q.1, z) z})
    (hE1 : ∀ z : ℤ, MeasurableSet {q : ℝ × Ω |
      q.2 ∈ good ∧ PriceSample.insEvent (N q.2) (B q.2) (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ))
        l (q.1, z) (z + 1)}) :
    (∫⁻ ω, ∫⁻ o, ENNReal.ofReal (((priceFamily N B (α : ℝ) W ζ g good).sample n l).meeting o ω)
        ∂Exchange.cuts (α : ℝ) ((n : ℝ) ^ (1 + ζ)) ∂P) =
      ENNReal.ofReal (α : ℝ) *
        ((∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) ((n : ℝ) ^ (1 + ζ)), P (insEv0 N B ζ good n l t z) ∂volume) +
         (∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) ((n : ℝ) ^ (1 + ζ)), P (insEv1 N B ζ good n l t z) ∂volume)) := by
  let s := (priceFamily N B (α : ℝ) W ζ g good).sample n l
  have hE0sec (t : ℝ) (z : ℤ) : MeasurableSet {ω | ω ∈ good ∧
      PriceSample.insEvent (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ)) l (t, z) z} := by
    have hπ : Measurable (fun ω : Ω => (t, ω)) := by fun_prop
    exact (hE0 z).preimage hπ
  have hE1sec (t : ℝ) (z : ℤ) : MeasurableSet {ω | ω ∈ good ∧
      PriceSample.insEvent (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ)) l (t, z) (z + 1)} := by
    have hπ : Measurable (fun ω : Ω => (t, ω)) := by fun_prop
    exact (hE1 z).preimage hπ
  have hinner (t : ℝ) (z : ℤ) : (∫⁻ ω, ENNReal.ofReal (s.meeting (t, z) ω) ∂P) =
      P (insEv0 N B ζ good n l t z) + P (insEv1 N B ζ good n l t z) := by
    have h := meeting_inner_lintegral (P := P) (N := N) (B := B) (α := (α : ℝ)) (W := W) (ζ := ζ)
      (g := g) (good := good) n l (t, z) (hE0sec t z) (hE1sec t z)
    exact h
  have hmA (z : ℤ) : Measurable (fun t : ℝ => P (insEv0 N B ζ good n l t z)) := by
    have hm : Measurable (fun t : ℝ => P (Prod.mk t ⁻¹'
        {q : ℝ × Ω | q.2 ∈ good ∧ PriceSample.insEvent (N q.2) (B q.2)
          (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ)) l (q.1, z) z})) :=
      measurable_measure_prodMk_left (ν := P) (hE0 z)
    exact hm
  have hmB (z : ℤ) : Measurable (fun t : ℝ => P (insEv1 N B ζ good n l t z)) := by
    have hm : Measurable (fun t : ℝ => P (Prod.mk t ⁻¹'
        {q : ℝ × Ω | q.2 ∈ good ∧ PriceSample.insEvent (N q.2) (B q.2)
          (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ)) l (q.1, z) (z + 1)})) :=
      measurable_measure_prodMk_left (ν := P) (hE1 z)
    exact hm
  have hbase := meeting_cuts_tonelli s P α ((n : ℝ) ^ (1 + ζ)) hmeas
  have htsum : (∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) ((n : ℝ) ^ (1 + ζ)),
        ∫⁻ ω, ENNReal.ofReal (s.meeting (t, z) ω) ∂P ∂volume) =
      (∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) ((n : ℝ) ^ (1 + ζ)), P (insEv0 N B ζ good n l t z) ∂volume) +
        (∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) ((n : ℝ) ^ (1 + ζ)), P (insEv1 N B ζ good n l t z) ∂volume) := by
    calc
      (∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) ((n : ℝ) ^ (1 + ζ)),
          ∫⁻ ω, ENNReal.ofReal (s.meeting (t, z) ω) ∂P ∂volume) =
          ∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) ((n : ℝ) ^ (1 + ζ)),
            (P (insEv0 N B ζ good n l t z) + P (insEv1 N B ζ good n l t z)) ∂volume := by
            apply tsum_congr
            intro z
            apply lintegral_congr_ae
            exact Filter.Eventually.of_forall fun t => hinner t z
      _ = (∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) ((n : ℝ) ^ (1 + ζ)), P (insEv0 N B ζ good n l t z) ∂volume) +
          (∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) ((n : ℝ) ^ (1 + ζ)), P (insEv1 N B ζ good n l t z) ∂volume) := by
          rw [← tsum_add]
          apply tsum_congr
          intro z
          exact lintegral_add_left (hmA z) _
      _ = _ := rfl
  rw [hbase, htsum]

end TetrominoDeposition.Exchange.PriceIdentity
