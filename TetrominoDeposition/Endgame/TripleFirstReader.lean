/-
Le Chen. Read every start and output on one clock record. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleFirstTarget
public import TetrominoDeposition.Cell.ProbeChoice
public import TetrominoDeposition.Endgame.TripleMiddleHeights

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.FirstInterval

open Graphical

/-- The two successive tests distinguish a realized value from a missing start. -/
def atWeight (n : ℕ) (j i : ℤ) (x : Counts × Marks) (q : ℤ) : Prop :=
  let w : Cell.Window := ⟨(0, n), bot_le⟩
  Cell.probe w i j q x ∧ ¬ Cell.probe w i j (q + 1) x

def array (v : ℝ) (n : ℕ) (x : Counts × Marks) : Offers.Rows :=
  fun j i => pick (atWeight n j i x) (fun q => (true, (q : ℝ) - n * v)) (false, 0)

lemma array_meas (v : ℝ) (n : ℕ) : Measurable (array v n) := by
  refine Measurable.of_eval fun j => Measurable.of_eval fun i => ?_
  let w : Cell.Window := ⟨(0, n), bot_le⟩
  exact measurable_pick (p := atWeight n j i)
    (f := fun _ q => (true, (q : ℝ) - n * v)) (a := fun _ => (false, 0))
    (fun q => (Cell.probe_meas w i j q).inter (Cell.probe_meas w i j (q + 1)).compl)
    (fun _ => measurable_const) measurable_const

def Reads (N : Counts) (b : Marks) (v : ℝ) (n : ℕ) (j : ℤ) (a : Offers.Row) : Prop :=
  ∀ i : ℤ, (Cell.passage N b 0 n i j = ⊥ → a i = (false, 0)) ∧
    ∀ q : ℤ, Cell.passage N b 0 n i j = ↑q → a i = (true, (q : ℝ) - n * v)

lemma array_reads {N : Counts} (h : good N) (b : Marks) (v : ℝ) (n : ℕ) (j : ℤ) :
    Reads N b v n j (array v n (N, b) j) := by
  intro i
  have he (q : ℤ) : atWeight n j i (N, b) q ↔ Cell.passage N b 0 n i j = ↑q :=
    Cell.exact_probe (w := ⟨(0, n), bot_le⟩) h
  constructor
  · intro hb
    apply pick_default
    intro q hq
    exact WithBot.coe_ne_bot (((he q).mp hq).symm.trans hb)
  · intro q hq
    refine pick_eq _ _ (i := q) ⟨(he q).mpr hq, ?_⟩
    exact fun k hk => WithBot.coe_inj.mp (((he k).mp hk).symm.trans hq)

variable {Ω : Type*}

def rows (data : LocalData Ω) (n : ℕ) := array data.v n ∘ AtCut.input data

variable [MeasurableSpace Ω] {P : Measure Ω} {θ : unitInterval} {data : LocalData Ω}

lemma rows_meas (hc : MarkedClocks θ P data.N data.A) (n : ℕ) :
    Measurable (rows data n) :=
  (array_meas data.v n).comp (AtCut.input_meas hc)

/-- The pinned output is measurable on every marked-clock realization. -/
lemma pinned_meas (hc : MarkedClocks θ P data.N data.A) (n : ℕ) :
    Measurable (pinnedHeight data n) := by
  obtain ⟨h, hm, he⟩ := AtCut.pinned_read data n
  rw [funext he]
  exact hm.comp (((AtCut.past_meas hc n).comp measurable_fst).prodMk measurable_snd)

end TetrominoDeposition.Endgame.Triple.FirstInterval
