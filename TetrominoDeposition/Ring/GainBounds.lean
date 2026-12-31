/-
Le Chen. Expected total gain from one additional launch. Book, Chapters 6 and 8.
-/
module

public import TetrominoDeposition.Ring.WordAverage
public import TetrominoDeposition.Ring.Rise
public import TetrominoDeposition.Ring.Peak
public import TetrominoDeposition.Ring.Miss
public import TetrominoDeposition.Cell.AnchorStay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} {a : Letter L}

/-- Every mark covers the anchor, where the diagonal reward is at least one. -/
lemma anchor_gain (ha : Landing.width a.2 < L) (f : Surface L) :
    f a.1 + 1 ≤ launch f a a.1 := by
  have hz := Cell.anchor_hit a.2
  obtain ⟨hr, hw, _⟩ := step_bounds _ _ hz
  have he := on_foot (a := a) ha hz f
  have hb := (Cell.real_row hz (fun c => f (a.1+c))).2 (mem_image_of_mem _ hr)
  simp only [Int.cast_zero, add_zero] at he hb
  rw [he]
  exact (add_le_add le_rfl (show (1 : ℝ) ≤ weight a.2 0 0 by exact_mod_cast hw)).trans hb

variable [NeZero L]

def massHeight (h : Surface L) : ℝ := ∑ x, h x

def increment (L : ℕ) [NeZero L] (μ : Measure Mark) (n : ℕ) : ℝ :=
  avg L μ (n+1) (fun w => massHeight (run w 0)) -
    avg L μ n (fun w => massHeight (run w 0))

lemma massHeight_launch (ha : Landing.width a.2 < L) (f : Surface L) :
    1 ≤ massHeight (launch f a) - massHeight f := by
  unfold massHeight
  rw [← Finset.sum_sub_distrib]
  exact (le_sub_iff_add_le'.mpr (anchor_gain ha f)).trans
    (Finset.single_le_sum (f := fun x => launch f a x - f x)
      (fun x _ => sub_nonneg.mpr (launch_grows ha f x)) (Finset.mem_univ a.1))

/-- Starting from zero, deleting the first launch costs at most four
per column even after applying the entire remaining word. -/
lemma massHeight_first {w : List (Letter L)} (ha : Landing.width a.2 < L) (hw : Fits w) :
    massHeight (run (a :: w) 0) - massHeight (run w 0) ≤ 4 * (L : ℝ) := by
  have hf : Fits [a] := by
    intro b hb
    rw [List.mem_singleton.mp hb]
    exact ha
  have hi (x : ZMod L) : run [a] 0 x ≤ (0 : Surface L) x + 4 := by
    simpa only [List.length_singleton, Nat.cast_one, mul_one, Pi.zero_apply, zero_add]
      using run_bound hf x
  change massHeight (run ([a] ++ w) 0) - massHeight (run w 0) ≤ _
  rw [run_append]
  unfold massHeight
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _x : ZMod L, (4 : ℝ) :=
      Finset.sum_le_sum fun x _ => sub_le_iff_le_add'.mpr (run_compare hw _ _ 4 hi x)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_comm]

omit [NeZero L] in
lemma prefix_cons (z : ℕ → Letter L) (n : ℕ) :
    (List.range (n+1)).map z = z 0 :: (List.range n).map (later 1 z) := by
  have e : z ∘ Nat.succ = later 1 z := by
    funext i
    change z (i+1) = z (1+i)
    rw [Nat.add_comm]
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, e]

variable {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z Y : Ω → ℕ → Letter L}

/-- The two streams may be coupled arbitrarily. Use the same stream
to delete the last launch, or its tail to delete the first. -/
lemma increment_difference (h : IID P (letterLaw L μ) Z) (hy : IID P (letterLaw L μ) Y)
    (n : ℕ) :
    increment L μ n =
      ∫ ω, massHeight (height (Z ω) (n+1)) - massHeight (height (Y ω) n) ∂P := by
  rw [increment, avg_prefix h (n+1), avg_prefix hy n]
  exact (integral_sub (prefix_integrable h (n+1) massHeight)
    (prefix_integrable hy n massHeight)).symm

variable [IsProbabilityMeasure P]

lemma increment_eq_expectedHeight (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (n : ℕ) :
    increment L μ n = (L : ℝ) * (expectedHeight L μ (n+1) - expectedHeight L μ n) := by
  have he (m : ℕ) :
      avg L μ m (fun w => massHeight (run w 0)) = (L : ℝ) * expectedHeight L μ m := by
    rw [avg_prefix h]
    change (∫ ω, ∑ x, height (Z ω) m x ∂P) = _
    rw [integral_finsetSum _ (fun x _ => prefix_integrable h m (fun p => p x))]
    simp only [column_expectation ha h, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
  rw [increment, he (n+1), he n, mul_sub]

theorem increment_bounds (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (n : ℕ) :
    1 ≤ increment L μ n ∧ increment L μ n ≤ 4 * (L : ℝ) := by
  have hi := prefix_integrable h (n+1) massHeight
  constructor
  · rw [increment_difference h h]
    have hc : (∫ _ : Ω, (1 : ℝ) ∂P) = 1 := by rw [integral_const, probReal_univ, one_smul]
    refine hc.symm.trans_le (integral_mono_ae (integrable_const (1 : ℝ))
      (hi.sub' (prefix_integrable h n massHeight)) ?_)
    filter_upwards [h.fits_ae ha] with ω hw
    have hf := hw (n+1)
    rw [List.range_succ, List.map_append, List.map_singleton] at hf
    change 1 ≤ massHeight (height (Z ω) (n+1)) - massHeight (height (Z ω) n)
    unfold height
    rw [List.range_succ, List.map_append, List.map_singleton, run_snoc]
    exact massHeight_launch (a := Z ω n) (fits_snoc hf).2 _
  · rw [increment_difference h (h.later 1)]
    refine (integral_mono_ae (hi.sub' (prefix_integrable (h.later 1) n massHeight))
      (integrable_const (4 * (L : ℝ))) ?_).trans_eq ?_
    · filter_upwards [h.fits_ae ha] with ω hw
      have hf := hw (n+1)
      rw [prefix_cons] at hf
      change massHeight (height (Z ω) (n+1)) - massHeight (height (later 1 (Z ω)) n) ≤ _
      unfold height
      rw [prefix_cons]
      refine massHeight_first (a := Z ω 0) (hf (Z ω 0) (by simp)) ?_
      exact fun b hb => hf b (List.mem_cons_of_mem _ hb)
    · rw [integral_const, probReal_univ, one_smul]

end TetrominoDeposition.Ring
