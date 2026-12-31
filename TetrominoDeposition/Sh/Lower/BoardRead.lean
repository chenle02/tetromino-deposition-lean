/-
Le Chen. The meeting test is a countable union of tests of attained values at one
deterministic cut. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Lower.BoardMeet
public import TetrominoDeposition.Sh.Contacts.ReaderPeak
public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Lower

open Graphical Contacts Contacts.Reader

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- The same coded peak gives a measurable surrogate for each
arrival, including a missing endpoint, and for each free value. -/
lemma anchorMeet_null (hN : Clocks P N) (t : Time) (m : ℕ) :
    NullMeasurableSet {ω | anchorMeet N t m ω} P := by
  let F := fun (s : Time) (j : ℤ) ω =>
    decode (code fun k => ∃ i, reaches (N ω) t 0 s i j k)
  let A := fun (z j : ℤ) ω => decode (code (reaches (N ω) t (t/2) t z j))
  have hf (s : Time) (j : ℤ) : Readable (F s j) :=
    read_peak fun k => test_exists fun i =>
      reaches_meas hN.1 measurable_const measurable_const t i j k
  have ha (z j : ℤ) : Readable (A z j) :=
    read_peak (reaches_meas hN.1 measurable_const measurable_const t z j)
  have hm (z j : ℤ) : MeasurableSet {ω | A z j ω + F (t/2) z ω = F t j ω} :=
    ((ha z j).map₂ (hf (t/2) z) (· + ·)) (fun ω v => v = F t j ω)
      fun v => hf t j (fun _ w => v = w) fun _ => test_const _
  have h : MeasurableSet {ω | ∃ z : ℤ, A z 0 ω + F (t/2) z ω = F t 0 ω ∧
      A z m ω + F (t/2) z ω = F t m ω} :=
    test_exists fun z => (hm z 0).inter (hm z m)
  refine h.nullMeasurableSet.congr ?_
  filter_upwards [(depth_and_good hN).2] with ω hn
  have hu (j : ℤ) : F t j ω = ↑(anchorScore N t 0 j ω) :=
    read_free_eq pathMaxima scoreMaxima hn (le_refl t) j
  have hv (z : ℤ) : F (t/2) z ω = ↑(continuation (N ω) (t/2) z) :=
    read_free_eq pathMaxima scoreMaxima hn (half_le_time t) z
  have hw (z j : ℤ) : A z j ω = best 1 (N ω) full (t/2) t z j :=
    read_best_eq pathMaxima hn (half_le_time t) (le_refl t) z j
  simpa only [mem_ofPred_eq, hu, hv, hw] using
    (anchorMeet_iff (N := N) (ω := ω) hn t m).symm

end TetrominoDeposition.Sh.Lower
