/-
Le Chen. The junction on a maximizing path. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.JunctionWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace Junction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {g : ℝ → ℝ} {h : TailParameters}
  {n : Counts} {b : Marks} {T d : Time} {x : ℤ} {a u ν p q R A S W w L : ℝ}

def budget (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (a u S : ℝ)
    (d T : Time) (ω : Ω) :=
  let g := velocity P N (marks ∘ M)
  S/2 + |scoreError P N M (d+T) u 0 ω| +
    ∑ w ∈ tests g a u T S, lastError N M g d T w ω

lemma expected (hm : MarkedClocks α P N M) (ho : RangeOrder h q R A)
    (ht : 1 ≤ (T:ℝ)) (hd : d ≤ T) (hu : |u| < a) (hk : h.K ∈ usable P N M h a q)
    (hn : supportedAt (velocity P N (marks ∘ M)) u ν) :
    let S := heightScale h (velocity P N (marks ∘ M)) a u T 1
    Integrable (budget P N M a u S d T) P ∧
    (∫ ω, budget P N M a u S d T ω ∂P) ≤ 651*S := by
  intro S
  let g := velocity P N (marks ∘ M)
  let I := tests g a u T S
  let Y := lastError N M g d T
  have hv := cell_convex hm
  have he := cell_even hm
  have hs : 0 < S := zero_lt_one.trans_le
    (root_exists (envelope_controlled ho.valid hv he hu ht) (le_refl 1)).1
  have hw (w : ℝ) (hi : w ∈ I) : Integrable (Y w) P ∧ (∫ ω, Y w ω ∂P) ≤ 208*S :=
    last_error hm ho ht hu hk d (test_slopes hv he hu (zero_lt_one.trans_le ht)
      hs ho.ratio hn hi)
  have hi (w : ℝ) (hw' : w ∈ I) := (hw w hw').1
  have hu' : (∫ ω, ∑ w ∈ I, Y w ω ∂P) ≤ 624*S := by
    rw [integral_finsetSum I hi]
    calc
      _ ≤ ∑ _w ∈ I, 208*S := Finset.sum_le_sum fun w hx => (hw w hx).2
      _ = (I.card:ℝ)*(208*S) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ 3*(208*S) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast tests_card g a u T S) (by positivity)
      _ = _ := by ring
  have ht' : (T:ℝ) ≤ ((d+T:Time):ℝ) := by simp
  have hd' : ((d+T:Time):ℝ) ≤ 2*(T:ℝ) := by
    rw [NNReal.coe_add,two_mul]
    exact add_le_add_left (show (d:ℝ) ≤ T from hd) _
  have hy := whole_height ho.valid hv he hu ht ht' hd'
  obtain ⟨hj,hb⟩ := error hm ho.valid (by linarith only [ho.moment] : 8 ≤ q) (ht.trans ht') hu hk
  have hc := integrable_const (μ:=P) (S/2)
  have hz : Integrable (fun ω => S/2 + |scoreError P N M (d+T) u 0 ω|) P := hc.add hj
  have hf : Integrable (fun ω => ∑ w ∈ I, Y w ω) P := integrable_finsetSum _ hi
  refine ⟨hz.add hf,?_⟩
  unfold budget
  dsimp only
  rw [integral_add hz hf,integral_add hc hj,integral_const,probReal_univ,one_smul]
  unfold I Y g at hu'
  unfold S at *
  linarith only [hs,hy,hb,hu']

end Junction

end TetrominoDeposition.Cell
