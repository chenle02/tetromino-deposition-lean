/-
Le Chen. A measurable reader for either restricted height. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalScanMeas
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {n : Counts} {b : Bits} {s t u : Time} {w : Set Time}
  {x y z i q : ℤ} {cs : List ℤ} {X : Profile ℝ} {r : ℝ} {k : Cut}

def valid (k : Cut) (s : Time) (y : ℤ) (r : ℝ) (p : Trail) (n : Counts) (b : Bits) :=
  Within k y r p ∧ scan n b s y (Ioc 0 s) p.1 p.2.1 p.2.2

/-- When a record fails the test, use the starting height at y.
The stay guarantees that this cannot increase the answer. -/
def entry (k : Cut) (s : Time) (y : ℤ) (r : ℝ) (p : Trail)
    (n : Counts) (b : Bits) (X : Profile ℝ) : ℝ := by
  classical
  exact if valid k s y r p n b then Endgame.offer X p else X y

def readValue (k : Cut) (s : Time) (y : ℤ) (r : ℝ)
    (n : Counts) (b : Bits) (X : Profile ℝ) : ℝ :=
  ⨆ p : Trail, entry k s y r p n b X

lemma valid_iff (hn : regular n) (p : Trail) :
    valid k s y r p n b ↔
      p ∈ {p ∈ routes n (marks b) 0 s y | Within k y r p} := by
  unfold valid
  rw [scan_iff (w := Ioc 0 s) hn (fun _ hv => hv.2)]
  exact and_comm

lemma entry_max (hn : good n) (hr : 0 ≤ r) :
    IsGreatest (range fun p => entry k s y r p n b X) (limited k y r n b s X) := by
  classical
  have hm := limited_max (b := b) hn hr k s y X
  constructor
  · obtain ⟨p,hp,he⟩ := hm.1
    exact ⟨p,by simpa only [entry,(valid_iff hn.1 p).mpr hp,ite_true] using he⟩
  · rintro _ ⟨p,rfl⟩
    simp only [entry]
    split
    · next h => exact hm.2 ⟨p,(valid_iff hn.1 p).mp h,rfl⟩
    · exact limited_stay hn hr

lemma read_eq (hn : good n) (hr : 0 ≤ r) :
    readValue k s y r n b X = limited k y r n b s X :=
  (entry_max hn hr).csSup_eq

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {A : Ω → Bits} {H : Ω → Profile ℝ}

lemma read_meas (hn : Measurable N) (hb : Measurable A) (hh : Measurable H)
    (k : Cut) (s : Time) (y : ℤ) (r : ℝ) :
    Measurable fun ω => readValue k s y r (N ω) (A ω) (H ω) := by
  classical
  refine Measurable.iSup (f := fun p ω => entry k s y r p (N ω) (A ω) (H ω)) fun p => ?_
  have hm : MeasurableSet {ω | valid k s y r p (N ω) (A ω)} :=
    (test_const _).inter (scan_meas hn hb y (fun i j =>
      stamp_measurable hn s (i,j) measurableSet_Ioc) p.1 p.2.1 p.2.2)
  exact Measurable.ite hm (hh.eval.add measurable_const) hh.eval

end TetrominoDeposition.Endgame
