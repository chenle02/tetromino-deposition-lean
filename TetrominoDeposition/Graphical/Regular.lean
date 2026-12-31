/-
On arbitrary input spaces, a repeated ring at one site and simultaneous
rings at two distinct sites both have probability at most the square of
the mesh length per cell. There are countably many pairs and horizons.
-/
module

public import TetrominoDeposition.Graphical.Inputs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped NNReal

namespace TetrominoDeposition.Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts}

def delta (N : Ω → Counts) (a : ℤ) (s t : Time) (ω : Ω) := N ω a t - N ω a s

lemma delta_meas (h : Clocks P N) (a : ℤ) (s t : Time) : Measurable (delta N a s t) :=
  h.1.eval.eval.sub h.1.eval.eval

lemma delta_nonzero (h : Clocks P N) (a : ℤ) (s r : Time) :
    P.real {ω | delta N a s (s+r) ω ≠ 0} ≤ (r : ℝ) := by
  unfold delta
  rw [(h.2.2.2.2 a s (s+r) le_self_add).measureReal_eq
    (p := fun k => k ≠ 0) (to_countable _).measurableSet, add_tsub_cancel_left]
  exact CountingPath.nonzero_bound r

lemma delta_pair (h : Clocks P N) {a b : ℤ} (hab : a ≠ b) (s r : Time) :
    P.real ({ω | delta N a s (s+r) ω ≠ 0} ∩ {ω | delta N b s (s+r) ω ≠ 0}) ≤ (r : ℝ)^2 := by
  let f := fun n : CountingPath.Record => n (s+r) - n s
  have hm : Measurable f := (measurable_pi_apply (s+r)).sub (measurable_pi_apply s)
  have hi : IndepFun (delta N a s (s+r)) (delta N b s (s+r)) P :=
    (h.2.2.1.indepFun hab).comp hm hm
  have eq := hi.measure_inter_preimage_eq_mul {k | k ≠ 0} {k | k ≠ 0}
    (to_countable _).measurableSet (to_countable _).measurableSet
  rw [sq]
  refine le_trans (le_of_eq ?_) (mul_le_mul (delta_nonzero h a s r)
    (delta_nonzero h b s r) measureReal_nonneg r.coe_nonneg)
  simp only [measureReal_def, ← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal eq

variable [IsProbabilityMeasure P]

/-- The same-site case tests the jump size. The other case tests both sites. -/
def collision (n : Counts) (a b : ℤ) (u : Time) : Prop :=
  ring n a u ∧ if a = b then leftLim (n a) u + 1 < n a u else ring n b u

def before (N : Ω → Counts) (a b : ℤ) (t : Time) : Set Ω :=
  {ω | Monotone (N ω a) ∧ Monotone (N ω b) ∧ ∃ u, u ≤ t ∧ collision (N ω) a b u}

lemma collision_step (h : Clocks P N) (a b : ℤ) (s r : Time) :
    P.real (before N a b (s+r)) ≤ P.real (before N a b s) + (r : ℝ)^2 := by
  let E := if a = b then {ω | 2 ≤ delta N a s (s+r) ω} else
    {ω | delta N a s (s+r) ω ≠ 0} ∩ {ω | delta N b s (s+r) ω ≠ 0}
  have sub : before N a b (s+r) ⊆ before N a b s ∪ E := by
    rintro ω ⟨ha, hb, u, hu, hr, hc⟩
    rcases le_or_gt u s with hus | hus
    · exact .inl ⟨ha, hb, u, hus, hr, hc⟩
    right
    have a₀ := ha.le_leftLim hus
    have a₁ := ha hu
    by_cases hab : a = b
    · simp only [E, ite_eq_left hab, mem_ofPred_eq, delta] at hc ⊢
      omega
    · simp only [E, ite_eq_right hab, mem_inter_iff, mem_ofPred_eq, delta] at hc ⊢
      exact ⟨(Nat.sub_pos_of_lt ((a₀.trans_lt hr.2).trans_le a₁)).ne',
        (Nat.sub_pos_of_lt (((hb.le_leftLim hus).trans_lt hc.2).trans_le (hb hu))).ne'⟩
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ?_))
  by_cases hab : a = b
  · simp only [E, ite_eq_left hab, delta]
    rw [(h.2.2.2.2 a s (s+r) le_self_add).measureReal_eq
      (p := fun k => 2 ≤ k) (to_countable _).measurableSet, add_tsub_cancel_left]
    exact CountingPath.two_bound _
  · simpa only [E, ite_eq_right hab] using delta_pair h hab s r

lemma collision_grid (h : Clocks P N) (a b : ℤ) (r : Time) (n : ℕ) :
    P.real (before N a b (n*r)) ≤ n * (r : ℝ)^2 := by
  induction n with
  | zero =>
    have he : before N a b 0 = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro ω ⟨_, _, u, hu, hr, _⟩
      exact hr.1.not_ge hu
    simp [he]
  | succ n ih =>
    simp only [Nat.cast_succ, add_mul, one_mul]
    exact (collision_step h a b _ _).trans (add_le_add ih le_rfl)

lemma collision_null (h : Clocks P N) (a b : ℤ) (t : Time) :
    P (before N a b t) = 0 := by
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_not_gt fun hp => ?_) measureReal_nonneg
  obtain ⟨n, hn⟩ := exists_nat_gt ((t : ℝ)^2 / P.real (before N a b t))
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hn₀ : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.cast_ne_zero.mp hn'.ne')
  have hm := collision_grid h a b (t / n) n
  rw [mul_div_cancel₀ _ hn₀, NNReal.coe_div, NNReal.coe_natCast] at hm
  apply (not_lt_of_ge hm)
  calc
    (n : ℝ) * ((t : ℝ) / n)^2 = (t : ℝ)^2 / n := by field_simp
    _ < P.real (before N a b t) := (div_lt_iff₀ hn').mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ hp).mp hn)

theorem regular_ae (h : Clocks P N) : ∀ᵐ ω ∂P, regular (N ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ a b : ℤ, ∀ k : ℕ, ω ∉ before N a b k :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr fun k => by
      simpa only [ae_iff, not_not, ofPred_mem_eq] using collision_null h a b k
  filter_upwards [hall, h.2.1] with ω hω hn
  intro a
  obtain ⟨h₀, ha, hc⟩ := hn a
  refine ⟨h₀, ha, hc, fun t => (CountingPath.finite_jumps ha t).subset ?_, ?_⟩
  · exact fun _ hu => ⟨hu.2.1, hu.1, hu.2.2⟩
  intro u hr
  obtain ⟨k, hk⟩ := exists_nat_ge u
  constructor
  · exact le_antisymm (le_of_not_gt fun hgt => hω a a k
      ⟨ha, ha, u, hk, hr, by simpa using hgt⟩) hr.2
  · intro b hb
    have hm := (hn b).2.1
    refine le_antisymm (le_of_not_gt fun hgt => ?_) (hm.leftLim_le le_rfl)
    exact hω a b k ⟨ha, hm, u, hk, hr, by simpa [hb.symm] using
      (show ring (N ω) b u from ⟨hr.1, hgt⟩)⟩

end TetrominoDeposition.Graphical
