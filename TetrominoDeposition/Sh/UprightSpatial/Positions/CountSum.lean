/-
Le Chen. I8a. Book, Chapter 20. Adapted from SQ1 Q9a, Sh/Spatial/CountSum.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Positions.CountMass
public import TetrominoDeposition.Cell.FixedRecoveryCosts

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Positions

open Upright
open Upright.Spatial (sites count)
open Graphical

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {t r : Time}

open Cell.FixedCount (budget charge fee winner_sum window_sum cover_sum moment_sum)

private lemma fee_sum (A x b : ℝ) (ha : 1 ≤ A) (j : ℕ)
    (f : ℤ → ℝ≥0∞) (v : ℝ≥0∞)
    (h : ∑' i, f i ≤
      ((2*(budget A x:ℝ≥0∞)+1) * (1+budget A x)^j) * v) :
    (∑' i, (budget A x:ℝ≥0∞) * (ENNReal.ofReal (A * Real.exp b) * f i)) ≤
      ENNReal.ofReal (fee A x j * Real.exp b) * v := by
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (mul_le_mul_right h _) _).trans_eq ?_
  unfold fee
  dsimp only
  simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ A)]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by norm_num) (by positivity)]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  ring

/-- One window about a common winner after a successful replacement. -/
def byWinner {S : Type*} [MeasurableSpace S] (P : Measure S) (M : S → Counts)
    (t r : Time) (j : ℕ) (x : ℝ) (W : S → ℤ) (d : ℕ) (i : ℤ) : ℝ≥0∞ :=
  charge P {w | |i - W w| ≤ (d:ℤ)} (fun w => count (M w) t r x) d j

/-- After a local failure a nearby counted site suffices. -/
def byWitness {S : Type*} [MeasurableSpace S] (P : Measure S) (M : S → Counts)
    (t r : Time) (j : ℕ) (x : ℝ) (d : ℕ) (i : ℤ) : ℝ≥0∞ :=
  charge P {w | ∃ k ∈ sites (M w) t r x, |i-k| ≤ (d:ℤ)}
    (fun w => count (M w) t r x) d j

/-- The successful and exceptional mechanisms can have different
budgets A and E. They use the same observation t,r, with no gate. -/
lemma sum_charges (hw : WordLaw) (hm : PathMaxima) (hrd : AnchorReader.{u})
    (hc : Clocks μ N) {j : ℕ} {h A E B D c δ β : ℝ} (ha : 1 ≤ A) (he : 1 ≤ E)
    (W : Ω → ℤ)
    (hs : ∀ i : ℤ,
      let d := budget A h
      let m := fun l : ℕ => budget E ((2:ℝ)^l)
      let Z := fun w => count (N w) t r h
      let U := {w | i ∈ sites (N w) t r h}
      NullMeasurableSet U μ ∧
      charge μ U Z 0 j ≤ (d:ℝ≥0∞) * (ENNReal.ofReal (A * Real.exp (A*h^δ)) *
        byWinner μ N t r j (B*h) W d i) +
        ∑' l : ℕ, (if h ≤ D*2^l then
          (m l:ℝ≥0∞) * (ENNReal.ofReal (E * Real.exp (-c * ((2:ℝ)^l)^β)) *
            byWitness μ N t r j (D*2^l) (m l) i) else 0)) :
    mass μ N t r (j+1) h ≤
      ENNReal.ofReal (fee A h j * Real.exp (A*h^δ)) * (1 + mass μ N t r j (B*h)) +
      ∑' l : ℕ, (if h ≤ D*2^l then
        ENNReal.ofReal (fee E (2^l) j * Real.exp (-c * ((2:ℝ)^l)^β)) *
          mass μ N t r (j+1) (D*2^l) else 0) := by
  let U := fun x w => sites (N w) t r x
  let Z := fun x w => count (N w) t r x
  let d := budget A h
  let m := fun l : ℕ => budget E ((2:ℝ)^l)
  let g := byWinner μ N t r j (B*h) W d
  let f := fun l => byWitness μ N t r j (D*2^l) (m l)
  let badTerm := fun l i => if h ≤ D * 2^l then
    (m l:ℝ≥0∞) * (ENNReal.ofReal (E * Real.exp (-c * ((2:ℝ)^l)^β)) * f l i) else 0
  have hf : ∀ x, ∀ᵐ w ∂μ, (U x w).Finite :=
    fun x => (hrd.2 Ω μ N hc).mono fun _ hh => sites_finite hm hh.1 t r x
  have hz := count_meas hw hm hrd hc t r h
  rw [mass, moment_sum (U h) j hz (fun i => (hs i).1) (hf h) (fun _ => rfl)]
  refine (tsum_le_tsum (fun i => (hs i).2)).trans ?_
  rw [tsum_add, tsum_comm (f := fun i l => badTerm l i)]
  refine add_le_add (fee_sum A h _ ha j g _ (winner_sum W (Z (B*h)) d j)) ?_
  refine tsum_le_tsum fun l => ?_
  by_cases hl : h ≤ D * 2^l
  · simp only [badTerm,hl,ite_true]
    exact fee_sum E (2^l) _ he j (f l) _
      (window_sum (U (D*2^l)) (Z (D*2^l)) (m l) j (hf _) (fun _ => rfl))
  · simp [badTerm,hl]

/-- Each recorded success or failure gets its own charge estimate.
Summation over the deterministic choices costs just their numbers. -/
lemma pieces (hw : WordLaw) (hm : PathMaxima) (hrd : AnchorReader.{u})
    (hc : Clocks μ N) {j : ℕ} {h A E B D c δ β : ℝ} (W : Ω → ℤ) (i : ℤ)
    (S : Fin (budget A h) → Set Ω)
    (F : (l : ℕ) → Fin (budget E ((2:ℝ)^l)) → Set Ω)
    (hs : ∀ q, NullMeasurableSet (S q) μ) (hf : ∀ l q, NullMeasurableSet (F l q) μ)
    (hcov : ∀ᵐ w ∂μ, i ∈ sites (N w) t r h ↔
      (∃ q, w ∈ S q) ∨ ∃ l : ℕ, h ≤ D * 2^l ∧ ∃ q, w ∈ F l q)
    (hg : ∀ q, charge μ (S q) (fun w => count (N w) t r h) 0 j ≤
      ENNReal.ofReal (A * Real.exp (A*h^δ)) * byWinner μ N t r j (B*h) W (budget A h) i)
    (hb : ∀ l : ℕ, h ≤ D * 2^l → ∀ q, charge μ (F l q) (fun w => count (N w) t r h) 0 j ≤
      ENNReal.ofReal (E * Real.exp (-c * ((2:ℝ)^l)^β)) *
        byWitness μ N t r j (D*2^l) (budget E (2^l)) i) :
    let d := budget A h
    let m := fun l : ℕ => budget E ((2:ℝ)^l)
    let Z := fun w => count (N w) t r h
    let U := {w | i ∈ sites (N w) t r h}
    NullMeasurableSet U μ ∧
    charge μ U Z 0 j ≤ (d:ℝ≥0∞) * (ENNReal.ofReal (A * Real.exp (A*h^δ)) *
      byWinner μ N t r j (B*h) W d i) +
      ∑' l : ℕ, (if h ≤ D*2^l then
        (m l:ℝ≥0∞) * (ENNReal.ofReal (E * Real.exp (-c * ((2:ℝ)^l)^β)) *
          byWitness μ N t r j (D*2^l) (m l) i) else 0) :=
  cover_sum (p := fun l => h ≤ D * 2^l) (V := fun l =>
      ENNReal.ofReal (E * Real.exp (-c * ((2:ℝ)^l)^β)) *
        byWitness μ N t r j (D*2^l) (budget E (2^l)) i)
    (count_meas hw hm hrd hc t r h) hs hf hcov hg hb

end TetrominoDeposition.Sh.UprightSpatial.Positions
