/-
Le Chen. The fixed and Poisson depth laws for both scanning directions. Book, Chapters 4 and
6.
We adapt the ordered path count in M. D. Penrose, Growth and roughness of the interface for
ballistic deposition (2008).
-/
module

public import TetrominoDeposition.Ring.ScanCount
public import TetrominoDeposition.Ring.CountExp
public import TetrominoDeposition.Ring.Factorial
public import TetrominoDeposition.Ring.Interval
public import TetrominoDeposition.Cell.DepthMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : Ω → ℕ → ZMod L}

lemma slice_depth_meas (s : Cell.EndFixed) (j m : ℕ) (x : ZMod L) :
    Measurable (fun z : ℕ → ZMod L => depth s (slice z j m) x) := by
  simpa only [slice,List.map_map,comp_def] using
    scan_meas ((List.range m).map (fun i => j+i)) (fun w => depth s w x)

lemma count_tail (h : IID P (uniformOn univ) X) (s : Cell.EndFixed) (j m : ℕ)
    (x : ZMod L) (k : ℕ) :
    P.real {ω | seek s (slice (X ω) j m) x k} ≤
      (m.choose k : ℝ) * (24 / (L : ℝ))^k := by
  let w := (List.range m).map (fun i => j+i)
  have hn : w.Nodup := List.nodup_range.map (fun _ _ e => Nat.add_left_cancel e)
  have ho : Cell.outputs.card = 4 := by decide
  have hi : Cell.inputs.card = 6 := by decide
  cases s with
  | output =>
    have he : (Cell.outputs.card * Cell.inputs.card : ℝ) = 24 := by rw [ho,hi]; norm_num
    simpa only [he,w,canScan,List.length_reverse,List.length_map,List.length_range,
      List.map_reverse,List.map_map,comp_def,seek,reach,slice] using
      scan_probability h Cell.outputs Cell.inputs (List.nodup_reverse.mpr hn) k x
  | input =>
    have he : (Cell.inputs.card * Cell.outputs.card : ℝ) = 24 := by rw [ho,hi]; norm_num
    simpa only [he,w,canScan,List.length_map,List.length_range,List.map_map,comp_def,
      seek,reach,slice] using scan_probability h Cell.inputs Cell.outputs hn k x

theorem count_depth (h : IID P (uniformOn univ) X) : CountDepth P X := by
  intro s j m x
  let D := fun ω => depth s (slice (X ω) j m) x
  have md : Measurable D := (slice_depth_meas s j m x).comp h.1
  have hd (ω) : D ω ≤ m := by
    simpa only [D,slice,List.length_map,List.length_range] using
      depth_le s (slice (X ω) j m) x
  have ht (k : ℕ) : P.real {ω | k ≤ D ω} ≤ (m.choose k : ℝ) * (24 / (L : ℝ))^k := by
    simpa only [D,seek_iff] using count_tail h s j m x k
  refine ⟨md,ht,?_⟩
  have he := count_exp md hd (by positivity) ht
  rwa [show Real.exp 1 * (24 / (L : ℝ)) * m = 24 * Real.exp 1 * m / L by ring] at he

theorem time_depth (h : IID P (uniformOn univ) X) : TimeDepth P X := by
  intro j m mj mm hi t ht s x
  have md : Measurable (fun p : (ℕ × ℕ) × (ℕ → ZMod L) =>
      depth s (slice p.2 p.1.1 p.1.2) x) :=
    measurable_from_prod_countable_right fun i => slice_depth_meas s i.1 i.2 x
  refine Cell.depth_law (fun ω => seek_zero s _ x) ?_
  intro k
  have hm : MeasurableSet {ω | k ≤ depth s (slice (X ω) (j ω) (m ω)) x} :=
    (md.comp ((mj.prodMk mm).prodMk h.1)) (Set.to_countable {n : ℕ | k ≤ n}).measurableSet
  constructor
  · simp only [seek_iff]
    exact hm.nullMeasurableSet
  · refine interval_average h.1 mj mm hi ht
      (fun i n => {z | seek s (slice z i n) x k}) ?_
      (fun n => (n.choose k : ℝ) * (24 / (L : ℝ))^k)
      (fun i n => count_tail h s i n x k)
      (poisson_search_sum L (Nat.pos_of_ne_zero (NeZero.ne L)) t k)
    intro i n
    simp only [seek_iff]
    exact slice_depth_meas s i n x (Set.to_countable {l : ℕ | k ≤ l}).measurableSet

end TetrominoDeposition.Ring
