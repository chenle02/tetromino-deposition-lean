/- Le Chen. T:independence. The law after deleting one class of letters. -/
module

public import TetrominoDeposition.Later.Basic.Independence.Deletion
public import TetrominoDeposition.Ring.Interval
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal
namespace TetrominoDeposition.Later.Basic.Columns

open Graphical _root_.TetrominoDeposition.Ring

open scoped Classical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → ℕ → Letter L} {K : Ω → ℕ} {t : Time}

def stoppedWord (K : Ω → ℕ) (Z : Ω → ℕ → Letter L) (ω : Ω) :=
  (List.range (K ω)).map (Z ω)

lemma prefix_meas (mk : Measurable K) (mz : Measurable Z) (A : Set (List (Letter L))) :
    MeasurableSet {ω | stoppedWord K Z ω ∈ A} := by
  let D (n : ℕ) := {u : Fin n → Letter L | List.ofFn u ∈ A}
  let E (n : ℕ) := {ω | K ω = n ∧ (fun j : Fin n => Z ω j.val) ∈ D n}
  have eq : {ω | stoppedWord K Z ω ∈ A} = ⋃ n, E n := by
    ext ω
    simp only [stoppedWord, mem_ofPred_eq, prefix_list, mem_iUnion, E, D, exists_eq_left']
  rw [eq]
  exact MeasurableSet.iUnion fun n => (mk (measurableSet_singleton n)).inter
    ((show Measurable (fun ω (j : Fin n) => Z ω j.val) from
      Measurable.of_eval fun _ => mz.eval) (Set.toFinite (D n)).measurableSet)

omit [IsProbabilityMeasure μ] in
lemma event_sum (h : IID P (letterLaw L μ) Z) (hi : IndepFun K Z P)
    (mk : Measurable K) (hk : HasLaw K (poissonMeasure t) P)
    (A : Set (List (Letter L))) :
    HasSum (fun n => (poissonMeasure t).real {n} * avg L μ n (A.indicator 1))
      (P.real {ω | stoppedWord K Z ω ∈ A}) := by
  let D (n : ℕ) := {u : Fin n → Letter L | List.ofFn u ∈ A}
  let E (n : ℕ) := {ω | K ω = n ∧ (fun j : Fin n => Z ω j.val) ∈ D n}
  have me (n) : MeasurableSet (E n) :=
    (mk (measurableSet_singleton n)).inter
      ((show Measurable (fun ω (j : Fin n) => Z ω j.val) from
        Measurable.of_eval fun _ => h.1.eval) (Set.toFinite (D n)).measurableSet)
  have disj : Pairwise (Disjoint on E) :=
    fun _ _ hne => Set.disjoint_left.mpr fun _ hx hy => hne (hx.1.symm.trans hy.1)
  have eq : {ω | stoppedWord K Z ω ∈ A} = ⋃ n, E n := by
    ext ω
    simp only [stoppedWord, mem_ofPred_eq, prefix_list, mem_iUnion, E, D, exists_eq_left']
  rw [eq]
  refine (disjoint_mass_sum P E me disj).congr_fun fun n => ?_
  have e : avg L μ n (A.indicator 1) = (wordLaw L μ n).real (D n) := by
    unfold avg
    rw [← integral_indicator_one (Set.toFinite (D n)).measurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall fun u => by by_cases hu : List.ofFn u ∈ A <;> simp [D,hu]
  simp only [e, measureReal_def, show P (E n) = _ from h.prefix_joint hi hk n (D n),
    ENNReal.toReal_mul, wordLaw]

lemma coefficient (t : Time) (q r : ℝ) (n i : ℕ) (hi : i ≤ n) :
    (poissonMeasure t).real {i} * r * (((t : ℝ)*q)^(n-i) / (n-i).factorial) =
    (poissonMeasure t).real {n} * ((n.choose i : ℝ) * q^(n-i) * r) := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, Nat.cast_choose ℝ hi,
    mul_pow, show (t : ℝ)^n = (t : ℝ)^i * (t : ℝ)^(n-i) from
      (congrArg (fun k : ℕ => (t : ℝ)^k) (Nat.add_sub_of_le hi).symm).trans (pow_add _ _ _)]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hi' : (i.factorial : ℝ) ≠ 0 := by positivity
  have hd : ((n-i).factorial : ℝ) ≠ 0 := by positivity
  field_simp

def factor (t : Time) (q : ℝ) := ∑' n : ℕ, ((t : ℝ)*q)^n / n.factorial

omit [IsProbabilityMeasure P] in
/-- The same Cauchy product factor works for every event of the remaining word. -/
lemma remove_factor (h : IID P (letterLaw L μ) Z) (D : Set (Letter L))
    (f : List (Letter L) → ℝ) {p : ℝ}
    (hs : HasSum (fun n => (poissonMeasure t).real {n} * avg L μ n (restrictWord D f)) p) :
    HasSum (fun n => (poissonMeasure t).real {n} * avg L μ n (f ∘ trim D))
      (p * factor t ((letterLaw L μ).real D)) := by
  have hc := hasSum_sum_range_mul_of_summable_norm hs.summable.norm
    (NormedSpace.norm_expSeries_div_summable ((t : ℝ) * (letterLaw L μ).real D))
  rw [hs.tsum_eq] at hc
  refine hc.congr_fun fun n => ?_
  rw [trim_avg h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi =>
    (coefficient t _ _ _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).symm

lemma trim_mass (h : IID P (letterLaw L μ) Z) (hi : IndepFun K Z P)
    (mk : Measurable K) (hk : HasLaw K (poissonMeasure t) P) (D : Set (Letter L))
    (A : Set (List (Letter L))) :
    P.real {ω | trim D (stoppedWord K Z ω) ∈ A} =
      P.real {ω | clear D (stoppedWord K Z ω) ∧ stoppedWord K Z ω ∈ A} *
        factor t ((letterLaw L μ).real D) := by
  have hb := event_sum h hi mk hk {w | clear D w ∧ w ∈ A}
  have hc := event_sum h hi mk hk {w | trim D w ∈ A}
  have eb : ({w | clear D w ∧ w ∈ A} : Set (List (Letter L))).indicator (1 : List (Letter L) → ℝ)
      = restrictWord D (A.indicator 1) := by
    funext w
    by_cases hw : clear D w <;> simp [restrictWord,hw,Set.indicator]
  have ec : ({w | trim D w ∈ A} : Set (List (Letter L))).indicator (1 : List (Letter L) → ℝ)
      = (A.indicator 1) ∘ trim D := by
    funext w
    simp [Set.indicator]
  rw [eb] at hb
  rw [ec] at hc
  exact hc.unique (remove_factor h D (A.indicator 1) hb)

end TetrominoDeposition.Later.Basic.Columns
