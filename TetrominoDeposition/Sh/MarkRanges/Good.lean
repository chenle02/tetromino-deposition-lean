/-
Le Chen. P:sh-chord A3, Chapter 20. The measurable exceptional set covers every optimal choice
on the grid. Adapted from Cell/ExceptionalSet and LevelZero.
-/
module

public import TetrominoDeposition.Sh.MarkRanges.Upper
public import TetrominoDeposition.Sh.MarkRanges.Lower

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

lemma grid_good_set_jar [IsProbabilityMeasure μ] (hc : Inputs μ P N M)
    (hf : WindowData H (centred (velocity P N M) o) a b T R A r q s D h)
    (ha : Estimates P N M H (velocity P N M) o a T q)
    (hk : H.K ∈ markUsable P N M o H a q)
    (hν : supportedAt (centred (velocity P N M) o) b ν)
    (hj : 0 < j) (hj' : (j:ℝ) ≤ 2*R) :
    let v := centred (velocity P N M) o
    ∃ F : Set Ω, MeasurableSet F ∧ P.real F ≤ R^(-(12000:ℝ))*r^(-q) ∧
      ∀ ω ∉ F, markControl (N ω) (M ω) v o a b ν 200000 A R h
        (width v a s b h) D (gridTime s j) s j := by
  intro v
  have ho := hf.ord
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hs := zero_lt_one.trans_le hf.duration
  obtain ⟨f,hf'⟩ := range_tests_of_convex hf.convex hf.slope hs hh ho.ratio hν
  have hI : Frame v a b ν R D h (4096*A) s j f :=
    ⟨hf.convex,hf.slope,hs,hν,hf',hh,by linarith only [ho.big],
      ho.grow,hj',zero_lt_one.trans_le hf.bigD,hf.widthLo,hf.widthHi⟩
  let G := {ω | ¬markControl (N ω) (M ω) v o a b ν 200000 A R h
    (width v a s b h) D (gridTime s j) s j}
  refine ⟨toMeasurable P G,measurableSet_toMeasurable _ _,?_,
    fun ω hω => not_not.mp (fun h => hω (subset_toMeasurable P G (show ω ∈ G from h)))⟩
  have he : P.real (toMeasurable P G) = P.real G := congrArg ENNReal.toReal (measure_toMeasurable G)
  rw [he]
  have hu := prefix_failure_jar hc hf ha hf' (support_le_width hf hν) j
  have hl := lower_failure_jar hf hk hj
  refine (real_event_le ?_).trans (((measureReal_union_le _ _).trans
    (add_le_add hu hl)).trans (grid_probability ho.ratio hf.level hj' hf'.card q))
  filter_upwards [search_event hc.1] with ω hn hω
  by_contra hbad
  obtain ⟨ht,hl'⟩ := not_or.mp hbad
  exact hω (mark_control hn.2 hI (not_not.mp hl') (not_not.mp ht) hf.bigD (by linarith only [ho.big]))

lemma level_zero_jar [IsProbabilityMeasure μ] (hc : Inputs μ P N M)
    (hf : WindowData H (centred (velocity P N M) o) a b T R A r q s D h)
    (ha : Estimates P N M H (velocity P N M) o a T q)
    (t : Time) (X : ℝ) :
    let v := centred (velocity P N M) o
    P.real {ω | ∃ z : ℤ, (z:ℝ) ∈ Icc X (X+R^8*D) ∧
      (s:ℝ)*v b+200000*A*h < lineScore (N ω) (M ω) z (spanWindow t s) .output (o+b)} ≤
      R^(-(12000:ℝ))*r^(-q) := by
  intro v
  have hs := zero_lt_one.trans_le hf.duration
  have hh := (tp_pos hf.time _).trans_le hf.height
  have ho := hf.ord
  have h₁ := own_slope_of_convex hf.convex hf.slope hs hh ho.period
  have h₂ := range_strips_jar hc hf ha h₁ hf.duration le_rfl t X 1 le_rfl
  rw [pieceTolerance,div_self hs.ne',Real.one_rpow,mul_one,one_mul,one_pow,mul_one,mul_one] at h₂
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (h₂.trans
    (budget_scale ho.period r q (zero_lt_one.trans_le hf.level)))
  rintro ω ⟨z,hz,hz'⟩
  exact ⟨z,hz,lt_of_le_of_lt (add_le_add_right (by
    linarith only [mul_pos (zero_lt_one.trans_le ho.big) hh] :
      56*(A*h) ≤ 200000*A*h) _) hz'⟩

end TetrominoDeposition.Sh.Link.MarkRanges
