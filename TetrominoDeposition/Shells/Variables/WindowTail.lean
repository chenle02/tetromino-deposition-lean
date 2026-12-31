/-
Le Chen. Summing over both copies, all signatures and all windows. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Windows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (Copies)
open Graphical (Counts)

lemma price_signatures (C : ℝ) (n k : ℕ) :
    (Fintype.card (Signature k × Bool) : ℝ) * (C * Real.exp (-precision n k)) =
      C * Real.exp (-((n:ℝ) + 1)) * (1/2)^k := by
  rw [precision, neg_add, Real.exp_add, Real.exp_neg (((k+1:ℕ):ℝ) * _),
    Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ) < 4)]
  simp only [Fintype.card_prod, Signature, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm 2 (k+1), pow_mul, div_pow, one_pow, pow_succ]
  field_simp

lemma geometric_union {A : Type*} [MeasurableSpace A] {M : Measure A}
    [IsProbabilityMeasure M] {c : ℝ} (hc : 0 ≤ c) {T : ℕ → Set A}
    (ht : ∀ k, M.real (T k) ≤ c * (1/2)^k) :
    M.real (⋃ k, T k) ≤ 2*c := by
  have h : Summable (fun k : ℕ => c * (1/2)^k) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have e : 2*c = ∑' k : ℕ, c * (1/2)^k := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  apply ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ 2*c)
  rw [e, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h]
  apply (measure_iUnion_le T).trans
  exact tsum_le_tsum fun k =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr (ht k)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Cell.Bits}

/-- The constant in the tail has no dependence on the width D, shell,
radius, or number of exchanges in a word. -/
theorem ready_tail (h : MarkedClocks α P N B)
    {S v F ε C m E} (he : Supplied (P.map (Cell.stored N B)) S v F ε C m E)
    (D : ℝ) (I : Band) (n : ℕ) :
    (pairLaw (P.map (Cell.stored N B))).real {z | readBand I z ∉ ready S.B D I E n}
      ≤ 2 * (C * Real.exp (-((n:ℝ)+1))) := by
  have := Cell.stored_prob h
  let Q := P.map (Cell.stored N B)
  let T := fun (k : ℕ) (s : Signature k × Bool) =>
    {z : Copies | side s.2 (act S.B D I (representative I k s.1) (readBand I z)) ∉ E I n k}
  have hs : {z | readBand I z ∉ ready S.B D I E n} ⊆ ⋃ k, ⋃ s, T k s := by
    intro z hz
    by_contra hn
    refine hz ⟨[], ?_⟩
    intro k s i
    by_contra hn'
    exact hn (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨(s,i),hn'⟩⟩)
  have hC : 0 ≤ C := zero_le_one.trans he.one
  refine (measureReal_mono hs).trans (geometric_union (by positivity) ?_)
  intro k
  rw [← price_signatures]
  refine (measureReal_iUnion_fintype_le (T k)).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun s _ => ?_
  have eq := selected_law h S.B D I (representative I k s.1) s.2
  have heq : (pairLaw Q).real (T k s) = (Q.map (crop I)).real (E I n k)ᶜ :=
    eq.measureReal_preimage (he.meas I n k).compl.nullMeasurableSet
  rw [heq, measureReal_def, Measure.map_apply (crop_meas _) (he.meas I n k).compl]
  exact he.tail I n k

end TetrominoDeposition.Shells.Variables
