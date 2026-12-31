/-
Le Chen. P:sh-chord A3, Chapter 20. Union over all dyadic subintervals and the finite family
of test tilts. Adapted from Cell/SpatialBudget and PrefixBudget.
-/
module

public import TetrominoDeposition.Sh.MarkRanges.Long

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkRanges

open Graphical Cell Cell.Chord

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}
  {o κ J W η ρ z₀ : ℝ}

variable {j : ℕ} {f : Finset ℝ}

lemma interval_budget_jar [IsProbabilityMeasure μ] (hc : Inputs μ P N M)
    (hf : WindowData H (centred (velocity P N M) o) a b T R A r q s D h)
    (ha : Estimates P N M H (velocity P N M) o a T q)
    (hw : rangeSlope (centred (velocity P N M) o) a b s h R w)
    (hν : |ν| ≤ D) (d t : Time) :
    let v := velocity P N M
    P.real (badInterval N M v d ν (R^8*D) (o+w) (A*h) t s) ≤ 8*stripBudget R r q := by
  intro v
  have ho := hf.ord
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hs := zero_lt_one.trans_le hf.duration
  have he := mul_pos (zero_lt_one.trans_le ho.big) hh
  have hJ : 2 ≤ R^8*D := by
    have h₁ := pow_le_pow_right₀ ho.period (by decide : (1:ℕ) ≤ 8)
    rw [pow_one] at h₁
    exact (by linarith only [h₁,ho.ratio] : 2 ≤ R^8).trans
      (le_mul_of_one_le_right (by positivity) hf.bigD)
  have hle (l : Time) (hl : 1 ≤ (l:ℝ)) (hu : (l:ℝ) ≤ s) :
      v (o+w) ≤ pieceTolerance s (A*h) l ∧ ∀ t : Time,
      P.real (outsideStrip N M v d ν (R^8*D) (o+w) (pieceTolerance s (A*h) l) t l) ≤
        4*stripBudget R r q*((l:ℝ)/s)^2 := by
    refine ⟨tolerance_window (w:=w) hf hw.1 hl hu,?_⟩
    intro u
    have h₁ := range_strips_jar hc hf ha hw hl hu
    have hp := budget_pos (zero_lt_one.trans_le ho.period) (zero_lt_one.trans_le hf.level) q
    rw [mul_assoc 4]
    exact spatial_union_jar h₁ (by linarith) (tolerance_pos he (zero_lt_one.trans_le hl) hs)
      (by positivity) ν d u
  have hmove : 2*|ν| ≤ R^8*D := by
    have h₁ := pow_le_pow_right₀ ho.period (by decide : (1:ℕ) ≤ 8)
    rw [pow_one] at h₁
    exact mul_le_mul (by linarith only [ho.ratio,h₁]) hν (abs_nonneg ν) (by positivity)
  have hm := dyadic_total_jar hc hmove hJ hs he d hle s hf.duration le_rfl t
  rw [pieceTolerance,div_self hs.ne',Real.one_rpow,mul_one,one_pow,mul_one] at hm
  exact hm.trans_eq (by ring)

lemma prefix_failure_jar [IsProbabilityMeasure μ] (hc : Inputs μ P N M)
    (hf : WindowData H (centred (velocity P N M) o) a b T R A r q s D h)
    (ha : Estimates P N M H (velocity P N M) o a T q)
    (ht : RangeTests (centred (velocity P N M) o) a b s h R f)
    (hν : |ν| ≤ D) (j : ℕ) :
    let v := velocity P N M
    P.real {ω | ¬prefixTestsAt (N ω) (M ω) v o ν R D h (4096*A) s j f} ≤
      j*(f.card*(8*stripBudget R r q)) := by
  intro v
  let G := fun i => fun w =>
    badInterval N M v (gridTime s j) ν (R^8*D) (o+w) (A*h) (gridTime s i) s
  have h₁ (i : ℕ) : P.real (⋃ w ∈ f, G i w) ≤ f.card*(8*stripBudget R r q) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun w hw => interval_budget_jar hc hf ha (ht.slopes w hw) hν _ _
  have h₂ : P.real (⋃ i ∈ Finset.range j, ⋃ w ∈ f, G i w) ≤
      j*(f.card*(8*stripBudget R r q)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => h₁ i)).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h₂
  intro ω hfail
  by_contra hb
  apply hfail
  intro i hi w hw Z hz u l hu hul hl
  have hn : ω ∉ G i w :=
    fun hw' => hb (mem_biUnion (Finset.mem_range.mpr hi) (mem_biUnion hw hw'))
  have hp : allDistances (N ω) (M ω) v (gridTime s j) ν (R^8*D) (o+w) (A*h)
      (gridTime s i) s := not_not.mp hn
  have he := (hp Z hz).inner u l hu hul hl
  exact he.raise (le_of_eq (by unfold spatialAllowance; ring))

end TetrominoDeposition.Sh.Link.MarkRanges
