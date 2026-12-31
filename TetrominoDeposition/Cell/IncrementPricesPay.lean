/-
Le Chen. The wait count, part 2b: the price difference pays the probability of two launches of
the reserved row, on events read from finite boxes. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.IncrementPricesRoom
public import TetrominoDeposition.Cell.SafePayment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open IncrementPrices
open scoped Classical Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {t Δ : Time} {y : ℤ} {b : ℝ}

/-- The ordinary rows -q, …, q of the box. -/
abbrev BoxRows (q : ℕ) := (Finset.Icc (-q : ℤ) q) → Row

def boxRows (N : Ω → Counts) (B : Ω → Bits) (q : ℕ) (ω : Ω) : BoxRows q :=
  fun j => (N ω j,siteBits (B ω) j)

/-- The reserved row q+1 of the box. -/
def lastRow (N : Ω → Counts) (B : Ω → Bits) (q : ℕ) (ω : Ω) : Row :=
  (N ω ((q:ℤ)+1),siteBits (B ω) ((q:ℤ)+1))

/-- The enlargement gain on the box word, before removing exits. -/
def packetGain (y : ℤ) (b : ℝ) (t : Time) (q : ℕ) (n : Counts) (B : Bits) : ℝ :=
  priced (y+1) 0 b (lineWord (runPair y 0 b) (packet t q n B)) -
    priced y 0 b (keepOrdinary (packet t q n B))

omit [IsProbabilityMeasure P] in
lemma boxRows_meas (h : MarkedClocks α P N B) (q : ℕ) : Measurable (boxRows N B q) :=
  Measurable.of_eval fun _ => (h.1.1.eval).prodMk ((siteBits_meas.comp h.2.1).eval)

/-- One box: the event may use only the ordinary rows. -/
lemma pay_box (h : MarkedClocks α P N B) (t : Time) (hy : 1 ≤ y) (b : ℝ) (q : ℕ)
    {A : Set (BoxRows q)} (hA : MeasurableSet A) {S : BoxRows q → Time} (hS : Measurable S)
    (hle : ∀ x ∈ A, Δ ≤ S x)
    (hg : ∀ᵐ ω ∂P, boxRows N B q ω ∈ A → pairIn Δ (S (boxRows N B q ω)) (lastRow N B q ω) →
      1 ≤ packetGain y b t q (N ω) (B ω)) :
    pairRate α Δ * P.real {ω | boxRows N B q ω ∈ A} ≤
      (∫ ω, safeGain y 0 b t q (N ω) (B ω) ∂P) + P.real (someExit y 0 t N B q) := by
  have hq : (q:ℤ)+1 ∉ Finset.Icc (-q : ℤ) q := by simp
  have e := pair_at h ((q:ℤ)+1) Δ (boxRows_meas h q) (box_indep h _ hq) hS hA hle
  rw [← e]
  let E := {ω | boxRows N B q ω ∈ A ∧ pairIn Δ (S (boxRows N B q ω)) (lastRow N B q ω)}
  let G := {ω | 1 ≤ packetGain y b t q (N ω) (B ω)}
  obtain ⟨hi,hn⟩ := safe_properties h t hy 0 b q
  refine (real_event_le (r:=G) ?_).trans ?_
  · filter_upwards [hg] with ω hω hE
    exact hω hE.1 hE.2
  · have := price_indicator _ hi hn zero_lt_one G (someExit y 0 t N B q) ?_
    · simpa only [one_mul] using this
    · intro ω hG hx
      have hne : ¬ exits (runPair y 0 b) t q (N ω) (B ω) := fun he => hx ⟨b,he⟩
      simp only [safeGain, hne, ite_false]
      exact hG

/-- All boxes: exits vanish in the limit, and the event on the line only has
to be read by every large box. -/
theorem pay_pair (h : MarkedClocks α P N B) (t : Time) (hy : 1 ≤ y) (b : ℝ)
    {A : (q : ℕ) → Set (BoxRows q)} (hA : ∀ q, MeasurableSet (A q))
    {S : (q : ℕ) → BoxRows q → Time} (hS : ∀ q, Measurable (S q))
    (hle : ∀ q, ∀ x ∈ A q, Δ ≤ S q x)
    (hg : ∀ q, ∀ᵐ ω ∂P, boxRows N B q ω ∈ A q →
      pairIn Δ (S q (boxRows N B q ω)) (lastRow N B q ω) →
        1 ≤ packetGain y b t q (N ω) (B ω))
    {F : Set Ω} (hF : ∀ᵐ ω ∂P, ω ∈ F → ∀ᶠ q : ℕ in atTop, boxRows N B q ω ∈ A q) :
    pairRate α Δ * P.real F ≤ hinge P N B t (y+1) 0 b - hinge P N B t y 0 b := by
  have hl := (safe_limit h t hy 0 b).add (exit_prob h t y 0)
  rw [add_zero] at hl
  have h0 : 0 ≤ pairRate α Δ := by
    unfold pairRate; have := α.2.1; positivity
  exact payment_limit h0 hl hF fun q => pay_box h t hy b q (hA q) (hS q) (hle q) (hg q)

end Competition

end TetrominoDeposition.Cell
