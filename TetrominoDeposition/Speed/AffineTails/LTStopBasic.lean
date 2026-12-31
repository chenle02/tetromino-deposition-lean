/-
Le Chen. Unit (iii) AffineTails lower tail: lower-threshold test sets on window
scores `wScoreR` at slope offset `0` and output site `i`, first-stop sets
`fstopLT` on candidate cut sets, their measurability in `futScoreMs c` and
`pastScoreMs t`, pairwise disjointness in the cut, the pointwise Markov bound
from `hn` (`NearbySpec` first-moment bound via `suffix_abs_integral_le_of_hn`),
and the `chainSet` probability bound from a one-stop union probability bound.
-/

module

public import TetrominoDeposition.Speed.AffineTails.ShiftChain
public import TetrominoDeposition.Speed.AffineTails.WindowLaw
public import TetrominoDeposition.Speed.AffineTails.Bridge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

variable {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {B : S → Bits} {read : Counts × Marks → ScoreField}

/-- Lower-threshold stop test: centred window score on `(c, t]` at site `i`
drops below `-R_thr`. -/
def testLT (u ν _h R_thr : ℝ) (t : Time) (i : ℤ) (c : Time) : Set S :=
  {ω | wScoreR P N B read u ν 0 i (wCT c t) ω < -R_thr}

/-- First grid stop set for `testLT` on candidate family `Cand`. -/
def fstopLT (u ν h R_thr : ℝ) (Cand : Time → Finset Time) (t : Time) (i : ℤ) (c : Time) :
    Set S :=
  testLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr t i c ∩
    (⋃ c' ∈ (Cand t).filter (fun c' => c < c'),
      testLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr t i c')ᶜ

lemma mem_testLT {u ν h R_thr : ℝ} {t c : Time} {i : ℤ} {ω : S} :
    ω ∈ testLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr t i c ↔
      wScoreR P N B read u ν 0 i (wCT c t) ω < -R_thr := Iff.rfl

lemma mem_fstopLT {u ν h R_thr : ℝ} {Cand : Time → Finset Time} {t : Time} {i : ℤ} {c : Time}
    {ω : S} :
    ω ∈ fstopLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr Cand t i c ↔
      ω ∈ testLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr t i c ∧
      ∀ c' ∈ Cand t, c < c' →
        ω ∉ testLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr t i c' := by
  simp only [fstopLT, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_filter,
    not_exists]
  tauto

lemma testLT_lt_right (u ν h R_thr : ℝ) (t : Time) (i : ℤ) (c : Time) {a : Time}
    (haw : a ≤ min c t) :
    MeasurableSet[futScoreMs (N := N) (B := B) read a]
      (testLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr t i c) := by
  unfold testLT
  exact wScoreR_lt_right u ν 0 i haw (-R_thr)

lemma testLT_lt_left (u ν h R_thr : ℝ) (t : Time) (i : ℤ) (c : Time) {a : Time}
    (hwa : t ≤ a) :
    MeasurableSet[pastScoreMs (N := N) (B := B) read a]
      (testLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr t i c) := by
  unfold testLT
  apply wScoreR_lt_left u ν 0 i (wCT c t) _ (-R_thr)
  rw [wCT_end]
  exact hwa

lemma fstopLT_fut_meas (u ν h R_thr : ℝ) (Cand : Time → Finset Time) {t : Time} {i : ℤ} {c : Time}
    (hCand : ∀ c' ∈ Cand t, c' ≤ t) (hc : c ∈ Cand t) :
    MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (fstopLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr Cand t i c) := by
  have hct : c ≤ t := hCand c hc
  have h1 : MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (testLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr t i c) :=
    testLT_lt_right u ν h R_thr t i c (le_min le_rfl hct)
  have hU : MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (⋃ c' ∈ (Cand t).filter (fun c' => c < c'),
        testLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr t i c') := by
    apply Finset.measurableSet_biUnion
    intro c' hc'
    have hlt : c < c' := (Finset.mem_filter.mp hc').2
    have hct' : c' ≤ t := hCand c' (Finset.mem_of_mem_filter c' hc')
    exact testLT_lt_right u ν h R_thr t i c' (le_min hlt.le (le_trans hlt.le hct'))
  exact h1.inter hU.compl

lemma fstopLT_past_meas (u ν h R_thr : ℝ) (Cand : Time → Finset Time) (t : Time) (i : ℤ)
    (c : Time) :
    MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      (fstopLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr Cand t i c) := by
  have h1 := testLT_lt_left (P := P) (N := N) (B := B) (read := read)
    u ν h R_thr t i c (le_refl t)
  have hU : MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      (⋃ c' ∈ (Cand t).filter (fun c' => c < c'),
        testLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr t i c') := by
    apply Finset.measurableSet_biUnion
    intro c' _
    exact testLT_lt_left u ν h R_thr t i c' (le_refl t)
  exact h1.inter hU.compl

lemma fstopLT_disj (u ν h R_thr : ℝ) (Cand : Time → Finset Time) (t : Time) (i : ℤ) :
    (↑(Cand t) : Set Time).PairwiseDisjoint
      (fstopLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr Cand t i) := by
  intro c1 hc1 c2 hc2 hne
  change Disjoint (fstopLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr Cand t i c1)
    (fstopLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr Cand t i c2)
  apply Set.disjoint_left.mpr
  intro ω hω1 hω2
  have h1 := (mem_fstopLT (P := P) (read := read)).mp hω1
  have h2 := (mem_fstopLT (P := P) (read := read)).mp hω2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (h1.2 c2 hc2 hlt) h2.1
  · exact (h2.2 c1 hc1 hgt) h1.1

lemma fstopLT_amb_meas (hread : Measurable read) (hM : MarkedClocks α P N B)
    (u ν h R_thr : ℝ) (Cand : Time → Finset Time) (t : Time) (i : ℤ) (c : Time) :
    MeasurableSet (fstopLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr Cand t i c) := by
  have h1 : MeasurableSet {ω : S | wScoreR P N B read u ν 0 i (wCT c t) ω < -R_thr} :=
    measurableSet_Iio.preimage (wScoreR_meas hread hM u ν 0 i (wCT c t))
  have hU : MeasurableSet (⋃ c' ∈ (Cand t).filter (fun c' => c < c'),
      testLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr t i c') := by
    apply Finset.measurableSet_biUnion
    intro c' _
    exact measurableSet_Iio.preimage (wScoreR_meas hread hM u ν 0 i (wCT c' t))
  exact h1.inter hU.compl

lemma chainSetLT_real_le {α : unitInterval}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hM : MarkedClocks α P N B) (hread : Measurable read)
    (u ν h R_thr p : ℝ) (hp : 0 ≤ p) (Cand : Time → Finset Time)
    (hCand_le : ∀ t' c', c' ∈ Cand t' → c' ≤ t')
    (hone : ∀ (t : Time) (i : ℤ),
      P.real (⋃ c ∈ Cand t, fstopLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr Cand t i c)
        ≤ p) :
    ∀ (t : Time) (l : List ℤ),
      P.real (chainSet Cand
        (fun t' i c => fstopLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr Cand t' i c)
        t l) ≤ p ^ l.length := by
  intro l t
  apply chainSet_real_le P Cand
    (fun t' i c => fstopLT (P := P) (N := N) (B := B) (read := read) u ν h R_thr Cand t' i c)
    (pastScoreMs (N := N) (B := B) read) (futScoreMs (N := N) (B := B) read) hp
  · intro t' i c
    exact fstopLT_amb_meas hread hM u ν h R_thr Cand t' i c
  · intro t' i c hc
    exact fstopLT_past_meas (P := P) (N := N) (B := B) (read := read) u ν h R_thr Cand t' i c
  · intro t' i c hc
    exact fstopLT_fut_meas (P := P) (N := N) (B := B) (read := read) u ν h R_thr Cand (hCand_le t') hc
  · intro t' i
    exact fstopLT_disj u ν h R_thr Cand t' i
  · intro t' c hc A hA
    exact pastScoreMs_mono (read := read) (hCand_le t' c hc) hA
  · intro c A Bset hA hB
    exact fut_left_real_mul (P := P) (read := read) hread_eq hM c hA hB
  · intro t' i
    exact hone t' i

end AffineTails
end TetrominoDeposition.Speed
