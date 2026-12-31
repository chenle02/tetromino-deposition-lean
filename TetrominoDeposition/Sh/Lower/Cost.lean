/-
Le Chen. C2 of P:sh-contacts. Integrating a redraw cost over prices and physical time.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Accumulate
public import TetrominoDeposition.Sh.Maxima
public import TetrominoDeposition.Sh.Scores

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Lower

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Cost at one cut and price. The event charged to the field at level
j is the contact with tolerance D·2^j and earlier weight one. -/
def failCost (P : Measure Ω) (N : Ω → Counts) (t s : Time) (n : ℕ) (a : ℤ)
    (J D c' om : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ∑' j : ℕ, if 8 * 2^m ≤ D * 2^j then
    ENNReal.ofReal (J * Real.exp (-c' * ((2 : ℝ)^j)^(1-om))) *
      (∫⁻ p, Contacts.weight (N p) t [(0,0)] [(n,0)] a (D * 2^j) 0 s ∂P) else 0

variable {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

/-- The factor k+1 in E:sh-contacts-10 is one at this order. -/
lemma cost_mean (hc : Clocks P N) (t : Time) (n : ℕ) (J D c' om : ℝ) (m : ℕ) :
    (∑' a : ℤ, ∫⁻ s in Ioc (0:ℝ) (t:ℝ), failCost P N t s.toNNReal n a J D c' om m) =
      ∑' j : ℕ, if 8 * 2^m ≤ D * 2^j then
        ENNReal.ofReal (J * Real.exp (-c' * ((2 : ℝ)^j)^(1-om))) *
          Contacts.moment P N t [(0,0)] [(n,0)] 1 (D * 2^j) else 0 := by
  let q := fun j : ℕ => if 8 * 2^m ≤ D * 2^j then
    ENNReal.ofReal (J * Real.exp (-c' * ((2 : ℝ)^j)^(1-om))) else 0
  have hh := Contacts.accumulate_eq pathMaxima scoreMaxima hc t [(0,0)] [(n,0)] 0
    q (fun j => D * 2^j)
  simpa only [q, Nat.zero_add, Nat.cast_one, one_mul, ite_mul, zero_mul, failCost] using hh

lemma cost_ae (hc : Clocks P N) (t : Time) (n : ℕ) (a : ℤ) (J D c' om : ℝ) (m : ℕ) :
    AEMeasurable (fun s : ℝ => failCost P N t s.toNNReal n a J D c' om m)
      (volume.restrict (Ioc (0 : ℝ) (t:ℝ))) := by
  unfold failCost
  refine AEMeasurable.tsum fun j => ?_
  by_cases h : 8 * 2^m ≤ D * 2^j
  · simp only [h, ↓reduceIte]
    exact (Contacts.mean_weight_ae pathMaxima scoreMaxima hc t [(0,0)] [(n,0)]
      a (D * 2^j) 0).const_mul _
  · simp only [h, ↓reduceIte]
    exact aemeasurable_const

/-- The complete price sum may be restricted to the latest half after
accounting for the level L and the further dyadic levels separately. -/
lemma cost_split (hc : Clocks P N) (t : Time) (n : ℕ) (J D c' om : ℝ) (L : ℕ) :
    (∑' a : ℤ, ∫⁻ s in Ioc ((t:ℝ)/2) (t:ℝ),
      failCost P N t s.toNNReal n a J D c' om L +
        ∑' e : ℕ, failCost P N t s.toNNReal n a J D c' om (L+e)) ≤
    (∑' a : ℤ, ∫⁻ s in Ioc (0:ℝ) (t:ℝ), failCost P N t s.toNNReal n a J D c' om L) +
      ∑' e : ℕ, ∑' a : ℤ, ∫⁻ s in Ioc (0:ℝ) (t:ℝ),
        failCost P N t s.toNNReal n a J D c' om (L+e) := by
  rw [tsum_comm (ι := ℕ), ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  refine (lintegral_mono_set (Ioc_subset_Ioc_left
    (show 0 ≤ (t:ℝ)/2 by positivity))).trans_eq ?_
  rw [lintegral_add_left' (cost_ae hc t n a J D c' om L),
    lintegral_tsum fun e => cost_ae hc t n a J D c' om (L+e)]

end TetrominoDeposition.Sh.Lower
