/-
Le Chen. Independence of the words on consecutive deterministic windows. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.WordMixture
public import TetrominoDeposition.Ring.Strip

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring.Passages

open Graphical Lift Returns

attribute [local instance] Lift.wordSpace Lift.wordSingleton

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private def assemble {L n : ℕ} (y : Fin n → Sources L) : List (Letter L) :=
  List.ofFn fun i => ((y i).1,Cell.cell (y i).2)

private def readBlock {L : ℕ} (j m : ℕ) (z : ℕ → Sources L) :=
  assemble (fun i : Fin m => z (j+i.val))

private lemma assemble_meas (L n : ℕ) [NeZero L] : Measurable (assemble (L:=L) (n:=n)) :=
  measurable_of_countable _

private lemma readBlock_meas (L j m : ℕ) [NeZero L] : Measurable (readBlock (L:=L) j m) := by
  have h : Measurable (fun z : ℕ → Sources L => fun i : Fin m => z (j+i.val)) :=
    Measurable.of_eval fun i => measurable_pi_apply (j+i.val)
  exact (assemble_meas L m).comp h

private lemma block_law {L : ℕ} [NeZero L] {ν : Measure (Sources L)} {Z : Ω → ℕ → Sources L}
    (hz : IID P ν Z) (j m : ℕ) :
    IdentDistrib (readBlock j m ∘ Z) (readBlock 0 m ∘ Z) P P :=
  (((hz.later j).prefix_law m).identDistrib ((hz.later 0).prefix_law m)).comp
    (assemble_meas L m)

private lemma fixed_blocks {L : ℕ} [NeZero L] {ν : Measure (Sources L)} {Z : Ω → ℕ → Sources L}
    (hz : IID P ν Z) (j m n : ℕ) :
    IndepFun (readBlock j m ∘ Z) (readBlock (j+m) n ∘ Z) P := by
  have h := ((hz.later j).strip m).comp (assemble_meas L m) (readBlock_meas L 0 n)
  simpa only [comp_def,readBlock,Ring.later,Nat.zero_add,Nat.add_assoc] using h

private lemma block_slice (L : ℕ) [NeZero L] (n : Counts) (b : Cell.Bits) (s t : Time) :
    readBlock (total (sites L n) s) (total (sites L n) t - total (sites L n) s)
      (colourRanks L n b) = sliceWord L n b s t := by
  apply List.ext_getElem <;> simp [sliceWord,word,readBlock,assemble,letter]

/-- Consecutive windows (s,t] and (t,u] use disjoint blocks. Their lengths
are independent increments of the total clock, even at degenerate cuts. -/
lemma slice_indep [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Cell.Bits}
    {α : unitInterval} {s t u : Time} (L : ℕ) [NeZero L] (hm : MarkedClocks α P N M)
    (hst : s ≤ t) (htu : t ≤ u) :
    IndepFun (fun ω => sliceWord L (N ω) (M ω) s t)
      (fun ω => sliceWord L (N ω) (M ω) t u) P := by
  let K := total ∘ (sites L ∘ N)
  let Z := fun ω => colourRanks L (N ω) (M ω)
  obtain ⟨mk,hz,hi⟩ := colourRanks_law L hm
  let index (k : Time → ℕ) := (k s,k t - k s,k u - k t)
  have ev (a : Time) : Measurable (fun k : Time → ℕ => k a) := measurable_pi_apply a
  have mi : Measurable index := (ev s).prodMk
    (((ev t).sub (ev s)).prodMk ((ev u).sub (ev t)))
  let m (d : ℕ × ℕ × ℕ) := d.2.1
  let r (d : ℕ × ℕ × ℕ) := d.2.2
  let f (d : ℕ × ℕ × ℕ) := readBlock (L:=L) d.1 (m d)
  let g (d : ℕ × ℕ × ℕ) := readBlock (L:=L) (d.1+m d) (r d)
  have ih : IndepFun (m ∘ (index ∘ K)) (r ∘ (index ∘ K)) P :=
    (total_steps L hm.1).indepFun_sub_sub hst htu
  have h := word_mixture (mi.comp mk) hz.1 (hi.comp mi measurable_id) m r ih f g
    (fun d => readBlock_meas L d.1 (m d)) (fun d => readBlock_meas L (d.1+m d) (r d))
    (fun d => fixed_blocks hz d.1 (m d) (r d)) (fun a => readBlock 0 a ∘ Z)
    (fun d => block_law hz d.1 (m d)) (fun d => block_law hz (d.1+m d) (r d))
  refine h.congr (Eventually.of_forall fun ω => block_slice L (N ω) (M ω) s t) ?_
  filter_upwards [regular_ae hm.1] with ω hn
  change readBlock (K ω s + (K ω t - K ω s)) (K ω u - K ω t) (Z ω) = _
  have hle : K ω s ≤ K ω t := total_mono L hn hst
  rw [Nat.add_sub_of_le hle]
  exact block_slice L (N ω) (M ω) t u

end TetrominoDeposition.Ring.Passages
