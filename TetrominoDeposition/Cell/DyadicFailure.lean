/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.DyadicPay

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

variable {m : Marks} {i j k : ℤ} {f : Finset ℝ} {F J : ℝ} {t₀ t₁ t₂ : Time}

def spatialFailure (N : Ω → Counts) (M : Ω → Bits) (v : ℝ → ℝ) (d : Time)
    (ν J w e : ℝ) (t s : Time) :=
  {ω | ¬spatialTest (N ω) (marks (M ω)) v d ν J w e t s}

def intervalFailure (N : Ω → Counts) (M : Ω → Bits) (v : ℝ → ℝ) (d : Time)
    (ν J w e : ℝ) (t s : Time) :=
  {ω | ¬allDistances (N ω) (marks (M ω)) v d ν J w e t s}

lemma leaf_failure (hc : MarkedClocks α P N M) (hν : |ν| ≤ 1) (hJ : 2 ≤ J)
    (hs : (s:ℝ) ≤ 2) (hv : v w ≤ e) (he : 0 ≤ e) (d t : Time) :
    P.real (intervalFailure N M v d ν J w e t s) ≤
      P.real (spatialFailure N M v d ν J w e t s) := by
  apply real_event_le
  filter_upwards [search_event hc.1] with ω h hfail htest
  exact hfail (fun _ hz => test_leaf h.1 h.2 hν hs hv he hJ hz htest)

lemma split_failure (hc : MarkedClocks α P N M) (hJ : 0 < J)
    (hL : 0 < L) (hs : 0 < (s:ℝ)) (he : 0 < e) (v : ℝ → ℝ)
    (ν w : ℝ) (d t : Time) :
    let A := intervalFailure N M v d ν J w (pieceTolerance L e ((s/2:Time):ℝ))
    P.real (intervalFailure N M v d ν J w (pieceTolerance L e s) t s) ≤
      P.real (spatialFailure N M v d ν J w (pieceTolerance L e s) t s) +
        (P.real (A t (s/2))+P.real (A (t+s/2) (s/2))) := by
  intro A
  refine le_trans (real_event_le ?_) ((measureReal_union_le _ _).trans
    (add_le_add_right (measureReal_union_le _ _) _))
  filter_upwards [search_event hc.1] with ω h hfail
  by_contra hf
  have h₁ := not_or.mp hf
  have h₂ := not_or.mp h₁.2
  exact hfail (half_pay h.1 h.2 hJ hL hs he (not_not.mp h₁.1)
    (not_not.mp h₂.1) (not_not.mp h₂.2))

end Chord

end TetrominoDeposition.Cell
