/- Le Chen. A confined height from an arbitrary record agreeing in the box. -/
module

public import TetrominoDeposition.Sh.Slab.Box
public import TetrominoDeposition.Endgame.LocalReader

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set Function
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Slab
open Graphical Cell Endgame

variable {n : Counts} {b : Bits} {s t u : Time} {x y z q : ℤ} {cs : List ℤ}
  {ρ v r : ℝ} {X : Profile ℝ} {k : Cut}

def candidate (ρ : ℝ) (k : Cut) (s : Time) (y : ℤ) (r : ℝ) (p : Trail)
    (n : Counts) (b : Bits) (X : Profile ℝ) :=
  if valid k s y r p n b then total ρ X p else X y

def read (ρ : ℝ) (k : Cut) (s : Time) (y : ℤ) (r : ℝ)
    (n : Counts) (b : Bits) (X : Profile ℝ) :=
  ⨆ p : Trail, candidate ρ k s y r p n b X

lemma candidate_max (hn : good n) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) :
    IsGreatest (range fun p => candidate ρ k s y r p n b X) (boxed ρ k y r n b s X) := by
  have hm := attained (ρ := ρ) (k := k) (b := b) (s := s) (y := y) (X := X) hn hr
  constructor
  · obtain ⟨p,hp,he⟩ := hm.1
    exact ⟨p,by simpa only [candidate,(valid_iff hn.1 p).mpr hp,ite_true] using he⟩
  · rintro _ ⟨p,rfl⟩
    simp only [candidate]
    split
    · next h => exact hm.2 ⟨p,(valid_iff hn.1 p).mp h,rfl⟩
    · exact floor_bound hn hρ hr

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits} {H : Ω → Profile ℝ}

lemma scan_trail (hn : Measurable N) (hb : Measurable B) (s : Time) (y : ℤ) (p : Trail) :
    MeasurableSet {w | scan (N w) (B w) s y (Ioc 0 s) p.1 p.2.1 p.2.2} :=
  scan_meas hn hb y (fun i j => stamp_measurable hn s (i,j) measurableSet_Ioc) p.1 p.2.1 p.2.2

lemma read_measurable (hn : Measurable N) (hb : Measurable B) (hh : Measurable H)
    (ρ : ℝ) (k : Cut) (s : Time) (y : ℤ) (r : ℝ) :
    Measurable fun w => read ρ k s y r (N w) (B w) (H w) := by
  refine Measurable.iSup (f := fun p w => candidate ρ k s y r p (N w) (B w) (H w)) fun p => ?_
  have hm : MeasurableSet {w | valid k s y r p (N w) (B w)} :=
    (test_const _).inter (scan_trail hn hb s y p)
  exact Measurable.ite hm (hh.eval.add measurable_const) hh.eval

lemma shift_entry {m : Counts} {e : Bits} {Y : Profile ℝ} (hn : regular n)
    (hr : 0 ≤ r) (he : ∀ i, distance i y ≤ r → n i = m i ∧ ∀ j, b (i,j) = e (i,j))
    (hx : ∀ i, distance i y ≤ r → X i - X y = Y i) (p : Trail) :
    candidate ρ .path s y r p n b X - X y = candidate ρ .path s y r p m e Y := by
  unfold candidate
  by_cases hp : valid .path s y r p n b
  · rw [ite_eq_left hp,ite_eq_left ((valid_local p he).mp hp)]
    have ht := (valid_iff hn _).mp hp
    have hw : distance p.2.1 y ≤ r := start_of_path ht.1 ht.2
    unfold total
    rw [← hx _ hw]
    ring
  · rw [ite_eq_right hp,ite_eq_right (mt (valid_local p he).mpr hp),
      ← hx y (by simpa [distance] using hr)]

theorem boxReader : BoxReader := by
  intro ρ hρ s y r hr
  refine ⟨fun w => read ρ .path s y r w.1.1 w.1.2 (fromBonds y w.2),
    read_measurable measurable_fst.fst measurable_fst.snd
      ((fromBonds_meas y).comp measurable_snd) ρ .path s y r,?_⟩
  intro n b X w hn he hb
  have hx : ∀ i, distance i y ≤ r → X i - X y = fromBonds y w.2 i :=
    fun _ hi => fromBonds_eq hr hb hi
  have hm := candidate_max (k := .path) (s := s) (y := y) (b := b) (X := X) hn hρ hr
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨p,hp⟩ := hm.1
    exact ⟨p,(shift_entry (ρ := ρ) (s := s) hn.1 hr he hx p).symm.trans
      (congrArg (fun v => v - X y) hp)⟩
  · rintro _ ⟨p,rfl⟩
    change candidate ρ .path s y r p w.1.1 w.1.2 (fromBonds y w.2) ≤ _
    rw [← shift_entry hn.1 hr he hx]
    exact sub_le_sub (hm.2 (mem_range_self p)) le_rfl

end TetrominoDeposition.Sh.Slab
