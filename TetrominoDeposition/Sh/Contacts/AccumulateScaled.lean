/-
Le Chen. T:sh-order. The recurrence with constants chosen before the allowance,
the lists and the field. Book, Chapter 20 (E:sh-contacts-11).
-/
module

public import TetrominoDeposition.Sh.Contacts.AccumulateBudget
public import TetrominoDeposition.Sh.Contacts.AccumulateStep

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

variable {I : ℝ → ℝ} {ρ lam A C x b : ℝ} {w ℓ : ℕ}

/-- The rounded allowance covers the final ages and still costs at most
9Ax. Both conclusions include the possibility of an integral 4bℓ. -/
lemma rounded_mark (hl : Cell.Slab.Lengths I ρ lam A C x b w ℓ)
    (hx : 1 ≤ x) (hA : 1 ≤ A) :
    x ≤ (⌈4 * b * ℓ⌉₊ : ℝ) ∧ (⌈4 * b * ℓ⌉₊ : ℝ) ≤ 9 * A * x := by
  obtain ⟨hb,_,_,_,_,_,hlo,hhi,_⟩ := hl
  have hx₀ := zero_le_one.trans hx
  have hAx := le_mul_of_one_le_left hx₀ hA
  have hround := Nat.ceil_lt_add_one (show 0 ≤ 4 * b * ℓ by positivity)
  constructor
  · exact le_trans (by linarith only [hx₀,hAx,hlo]) (Nat.le_ceil (4 * b * ℓ))
  · linarith only [hround,hx,hAx,hhi]

namespace Absorb

/-- E bounds the new tolerance in units of the slab length. -/
def stepBudget (k : ℕ) (A K₀ p E C : ℝ) : ℝ :=
  enlarged (max (markBudget k A K₀ p) E) C A

lemma stepBudget_one (k : ℕ) (A K₀ p E C : ℝ) : 1 ≤ stepBudget k A K₀ p E C :=
  enlarged_one ((markBudget_one k A K₀ p).trans (le_max_left _ E)) C A

end Absorb

/-- A per-cut estimate with a single successful charge and a dyadic
error implies the step used in the induction over all samples. -/
lemma scaled_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) {U V : Sources} (hU : U ≠ []) (hV : V ≠ [])
    {k L : ℕ} {R X K K₀ p E D c om J : ℝ} {B : ℝ≥0∞}
    (hl : Cell.Slab.Lengths I ρ lam A C x b w ℓ) (hx : 1 ≤ x) (hA : 1 ≤ A)
    (hR : 0 ≤ R) (hRp : R ≤ x^p) (hL : (L : ℝ) ≤ 9 * A * x)
    (hX : X ≤ E * ℓ) (hK₀ : 1 ≤ K₀)
    (hB : B ≤ ENNReal.ofReal (K₀ * R^2 * Real.exp (1.2 * ℓ * I b)))
    (hJ : 0 ≤ J) (hK : Absorb.stepBudget k A K₀ p E C ≤ K)
    (hstep : ∀ (a : ℤ) (s : Time), 0 < s → s ≤ t →
      (∫⁻ ω, weight (N ω) t U V a x k s ∂P) ≤
        B * (∫⁻ ω, charge (N ω) t U V a L R k X s ∂P) +
        ∑' j : ℕ, (if x ≤ D * 2^j then
          ENNReal.ofReal (J * Real.exp (-c * ((2 : ℝ)^j)^(1 - om))) *
            (∫⁻ ω, weight (N ω) t U V a (D * 2^j) k s ∂P) else 0)) :
    moment P N t U V (k+1) x ≤
      ENNReal.ofReal (K * (1 + x)^K * Real.exp (K * x ^ (1 - lam))) *
        moment P N t U V k (K * x ^ (1 + ρ)) +
      Cell.FixedCount.tail (moment P N t U V (k+1)) J D c (1 - om) x := by
  let Z := max (Absorb.markBudget k A K₀ p) E
  have hz : Absorb.markBudget k A K₀ p ≤ Z := le_max_left _ _
  have hz₁ := (Absorb.markBudget_one k A K₀ p).trans hz
  have hI : 0 ≤ (ℓ : ℝ) * I b :=
    le_trans (Real.rpow_nonneg (zero_le_one.trans hx) (1/2 : ℝ)) hl.2.2.2.2.2.2.2.2.1
  have hcost := Absorb.charge_budget hx hA hR hRp hL hK₀ hI hB hz
  have hm := moment_mono P N t U V k
  have hX' : X ≤ Z * ℓ :=
    hX.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine (accumulate_step hp hs hc t hU hV L R k X B hJ hstep).trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (Absorb.rescale hm hl hx hz₁ hK)
  exact (mul_le_mul_left hcost _).trans (mul_le_mul_right (hm hX') _)

end TetrominoDeposition.Sh.Contacts
