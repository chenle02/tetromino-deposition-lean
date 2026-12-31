/-
Le Chen. Simultaneous access to each possible intermediate site. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerConnectionPoisson

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.PowerConnection

open Graphical SpatialTest

universe u

/-- The choice of intermediate site will depend on the clocks.
Take both marginal bounds on this deterministic set first. -/
def sites (i : ℤ) (r : ℝ) : Finset ℤ :=
  Finset.Icc (i - ⌈r⌉₊) (i + ⌈r⌉₊)

lemma mem_sites {i z : ℤ} {r : ℝ} (hz : |(z : ℝ) - i| ≤ r) : z ∈ sites i r := by
  have h : |z - i| ≤ (⌈r⌉₊ : ℤ) := by exact_mod_cast hz.trans (Nat.le_ceil r)
  rw [abs_le] at h
  exact Finset.mem_Icc.mpr (by omega)

lemma card_sites (i : ℤ) {r : ℝ} (hr : 0 ≤ r) : ((sites i r).card : ℝ) ≤ 2 * r + 3 := by
  have eq : (sites i r).card = 2 * ⌈r⌉₊ + 1 := by
    rw [sites, Int.card_Icc]
    omega
  rw [eq]
  push_cast
  linarith [Nat.ceil_lt_add_one hr]

variable {α : unitInterval} {a d : Time} {i x z : ℤ}

def arms (α : unitInterval) (a d : Time) (i : ℤ) (L : ℝ) (n : Counts) (M : Bits) : Prop :=
  ∀ z ∈ sites i (2 * L), ∀ b : Bool,
    (α : ℝ) * ((d : ℝ) - a) / 2 ≤ (outward b n M a d z : ℝ)

lemma arms_fail {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Bits} (hα : 0 < (α : ℝ))
    (hc : MarkedClocks α P N M) (had : a ≤ d) (i : ℤ) {L : ℝ} (hl : 1 ≤ L) :
    P.real {ω | ¬ arms α a d i L (N ω) (M ω)} ≤
      14 * L * Real.exp (-(rate * ((α : ℝ) * ((d : ℝ) - a)))) := by
  let A := fun z b => {ω | (outward b (N ω) (M ω) a d z : ℝ) <
    (α : ℝ) * ((d : ℝ) - a) / 2}
  let Z := sites i (2 * L)
  let p := Real.exp (-(rate * ((α : ℝ) * ((d : ℝ) - a))))
  have sub : {ω | ¬arms α a d i L (N ω) (M ω)} ⊆ ⋃ z ∈ Z, A z false ∪ A z true := by
    intro ω hω
    by_contra hn
    refine hω fun z hz b => le_of_not_gt fun e => hn (mem_biUnion hz ?_)
    cases b
    · exact Or.inl e
    · exact Or.inr e
  refine (measureReal_mono (μ := P) sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _z ∈ Z, (p + p) := by
      refine Finset.sum_le_sum fun z _ => (measureReal_union_le _ _).trans ?_
      exact add_le_add (short_arm hα hc had z false) (short_arm hα hc had z true)
    _ ≤ 14 * L * p := by
      have hZ : (Z.card : ℝ) ≤ 7 * L :=
        (card_sites i (show 0 ≤ 2 * L by linarith)).trans (by linarith)
      rw [Finset.sum_const, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hZ (show 0 ≤ p from (Real.exp_pos _).le)]

lemma arms_reach {L : ℝ} {n : Counts} {M : Bits} (hn : good n) (had : a ≤ d)
    (h : arms α a d i L n M) (hz : |(z : ℝ) - i| ≤ 2 * L)
    (hx : |(x : ℝ) - z| ≤ (α : ℝ) * ((d : ℝ) - a) / 2) :
    passage n (marks M) a d x z ≠ ⊥ := by
  have e (b) : |x - z| ≤ (outward b n M a d z : ℤ) := by
    exact_mod_cast hx.trans (h z (mem_sites hz) b)
  apply (cellReach.{0}.1 n hn M a d had x z).mpr
  have l := abs_le.mp (e false)
  have r := abs_le.mp (e true)
  omega

end TetrominoDeposition.Cell.PowerConnection
