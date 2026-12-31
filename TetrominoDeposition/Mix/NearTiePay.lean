/-
Le Chen. L:mix-n-g02: the payment in one box. An event of the
ordinary rows, with a time that they choose, and the launches of the extra row before that
time. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NearTieRow
public import TetrominoDeposition.Cell.IncrementPricesPay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

open Graphical
open Cell Cell.IncrementPrices Cell.Competition

namespace NearTie

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {κ δ b : ℝ} {t Δ : Time} {y : ℤ}

/-- The two counts of a row, from its clock and its marks. -/
def pairsOf (x : Row) : Pairs := fun e => stream e (fun _ => x.1) (fun k => x.2 k.2) 0

lemma pairsOf_meas : Measurable pairsOf := by
  have h : Measurable fun x : Row =>
      (((fun _ => x.1), fun k => x.2 k.2) : Counts × Bits) :=
    (Measurable.of_eval fun _ => measurable_fst).prodMk
      (Measurable.of_eval fun k => (measurable_pi_apply k.2).comp measurable_snd)
  exact Measurable.of_eval fun e => ((stream_measurable e).comp h).eval

omit [MeasurableSpace Ω] in
lemma rowPairs_eq (c : ℤ) (ω : Ω) : rowPairs N B c ω = pairsOf (N ω c,siteBits (B ω) c) := rfl

/-- The chance that the extra row pays, at a time chosen by the box. -/
theorem pays_box (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (hκ : 0 < κ) (hκ1 : κ < 1/4)
    (hΔ : (α : ℝ) * Δ = κ/2) (q : ℕ) {A : Set (BoxRows q)} (hA : MeasurableSet A)
    {S : BoxRows q → Time} (hS : Measurable S) (hle : ∀ x ∈ A, Δ ≤ S x ∧ S x ≤ t) :
    payRate κ * P.real {ω | boxRows N B q ω ∈ A} ≤ P.real {ω | boxRows N B q ω ∈ A ∧
      pays α Δ t (S (boxRows N B q ω),rowPairs N B ((q:ℤ)+1) ω)} := by
  have hq : (q:ℤ)+1 ∉ Finset.Icc (-q : ℤ) q := by simp
  have hR : Measurable fun ω => (N ω ((q:ℤ)+1),siteBits (B ω) ((q:ℤ)+1)) :=
    (h.1.1.eval).prodMk ((siteBits_meas.comp h.2.1).eval)
  have hY : Measurable (rowPairs N B ((q:ℤ)+1)) := pairsOf_meas.comp hR
  have hi : IndepFun (boxRows N B q) (rowPairs N B ((q:ℤ)+1)) P :=
    (box_indep h _ hq).comp measurable_id pairsOf_meas
  let D : Set (BoxRows q × Pairs) := {z | pays α Δ t (S z.1,z.2)}
  have hD : MeasurableSet D :=
    ((hS.comp measurable_fst).prodMk measurable_snd) (pays_meas α Δ t)
  have p0 : 0 ≤ payRate κ := (payRate_pos hκ).le
  have key := product_bound (q := ENNReal.ofReal (payRate κ)) (boxRows_meas h q) hY hi hA hD
    (fun x hx => by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (pays_prob h hα hκ hκ1 hΔ (hle x hx).1 (hle x hx).2 _))
  have h3 := ENNReal.toReal_mono (measure_ne_top _ _) key
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal p0] at h3
  exact h3

/-- One box: if the event and the launches of the extra row gain at least δ, the event is paid
for by the gain and the exits. -/
theorem near_pay_box (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (hκ : 0 < κ) (hκ1 : κ < 1/4)
    (hΔ : (α : ℝ) * Δ = κ/2) (hy : 1 ≤ y) (hδ : 0 < δ) (q : ℕ) {A : Set (BoxRows q)}
    (hA : MeasurableSet A) {S : BoxRows q → Time} (hS : Measurable S)
    (hle : ∀ x ∈ A, Δ ≤ S x ∧ S x ≤ t)
    (hg : ∀ᵐ ω ∂P, boxRows N B q ω ∈ A →
      pays α Δ t (S (boxRows N B q ω),rowPairs N B ((q:ℤ)+1) ω) →
        δ ≤ packetGain y b t q (N ω) (B ω)) :
    δ * (payRate κ * P.real {ω | boxRows N B q ω ∈ A}) ≤
      (∫ ω, safeGain y 0 b t q (N ω) (B ω) ∂P) + δ * P.real (someExit y 0 t N B q) := by
  refine (mul_le_mul_of_nonneg_left (pays_box h hα hκ hκ1 hΔ q hA hS hle) hδ.le).trans ?_
  let G := {ω | δ ≤ packetGain y b t q (N ω) (B ω)}
  obtain ⟨hi,hn⟩ := safe_properties h t hy 0 b q
  refine (mul_le_mul_of_nonneg_left (real_event_le (r := G) ?_) hδ.le).trans ?_
  · filter_upwards [hg] with ω hω hE
    exact hω hE.1 hE.2
  · refine price_indicator _ hi hn hδ G (someExit y 0 t N B q) ?_
    intro ω hG hx
    have hne : ¬ exits (runPair y 0 b) t q (N ω) (B ω) := fun he => hx ⟨b,he⟩
    simp only [safeGain, hne, ite_false]
    exact hG

end NearTie

end TetrominoDeposition.Mix
