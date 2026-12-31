/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.LowerBudget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {m : Marks} {i j : ℕ} {f : Finset ℝ} {X₀ K : ℝ}
  {sites gains : ℕ → ℤ} {rad err : ℕ → ℝ} {U₀ : ℕ → Set ℝ}

lemma grid_good_set (hc : MarkedClocks α P N M)
    (hf : RangeFrame H (velocity P N (marks ∘ M)) a b T R A r q s D h)
    (ha : RangeLaw P N M H (velocity P N (marks ∘ M)) a T q)
    (hk : H.K ∈ usable P N M H a q)
    (hν : supportedAt (velocity P N (marks ∘ M)) b ν)
    (hj : 0 < j) (hj' : (j:ℝ) ≤ 2*R) :
    let v := velocity P N (marks ∘ M)
    ∃ F : Set Ω, MeasurableSet F ∧ P.real F ≤ R^(-(12000:ℝ))*r^(-q) ∧
      ∀ ω ∉ F, partitionControl (N ω) (marks (M ω)) v a b ν 200000 A R h
        (width v a s b h) D (gridTime s j) s j := by
  intro v
  have ho := hf.ord
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hs := zero_lt_one.trans_le hf.duration
  obtain ⟨f,hf'⟩ := range_tests hf.convex hf.even hf.slope hs hh ho.ratio hν
  have hI : GridInputs v a b ν R D h (4096*A) s j f :=
    ⟨hf.convex,hf.even,hf.slope,hs,hν,hf',hh,by linarith only [ho.big],
      ho.grow,hj',zero_lt_one.trans_le hf.bigD,hf.widthLo,hf.widthHi⟩
  let G := {ω | ¬partitionControl (N ω) (marks (M ω)) v a b ν 200000 A R h
    (width v a s b h) D (gridTime s j) s j}
  refine ⟨toMeasurable P G,measurableSet_toMeasurable _ _,?_,
    fun ω hω => not_not.mp (fun h => hω (subset_toMeasurable P G (show ω ∈ G from h)))⟩
  have he : P.real (toMeasurable P G) = P.real G := congrArg ENNReal.toReal (measure_toMeasurable G)
  rw [he]
  have hu := prefix_failure hc hf ha hf' (supported_bound hc hν) j
  have hl := lower_failure hf hk hj
  refine (real_event_le ?_).trans (((measureReal_union_le _ _).trans
    (add_le_add hu hl)).trans (grid_probability ho.ratio hf.level hj' hf'.card q))
  filter_upwards [search_event hc.1] with ω hn hω
  by_contra hbad
  obtain ⟨ht,hl'⟩ := not_or.mp hbad
  exact hω (control_grid hn.2 hI (not_not.mp hl') (not_not.mp ht) (by linarith only [ho.big]))

end Chord

end TetrominoDeposition.Cell
