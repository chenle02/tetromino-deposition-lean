/- Le Chen. V.1. Recover the exact minimum over a closed bin. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.MeetingsTarget
public import TetrominoDeposition.Sh.Anchor.Agreement
public import TetrominoDeposition.Cell.ShortfallTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Loss

open Graphical (Time Counts Clocks)
open Anchor
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Shells (History before time)
open SlabCost (cost)
open Cell (shortOsc)
open Graphical (good)

def peakBin (i : ℤ) (n : ℕ) (f : ℤ → ℝ) : ℝ :=
  (Finset.Icc (-(n:ℤ)) n).sup'
    ⟨0, Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩ fun j => f (i+j)

lemma peak_is_max (i : ℤ) (n : ℕ) (f : ℤ → ℝ) :
    ∃ j : ℤ, j ∈ Finset.Icc (-(n:ℤ)) n ∧ peakBin i n f = f (i+j) :=
  Finset.exists_mem_eq_sup' _ (fun j => f (i+j))

lemma le_peak {i j : ℤ} {n : ℕ} (f : ℤ → ℝ) (h : j ∈ Finset.Icc (-(n:ℤ)) n) :
    f (i+j) ≤ peakBin i n f :=
  Finset.le_sup' (f := fun j => f (i+j)) h

lemma peak_center (i : ℤ) (n : ℕ) (f : ℤ → ℝ) : f i ≤ peakBin i n f := by
  simpa only [add_zero] using le_peak (i:=i) (n:=n) (j:=0) f
    (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)

lemma peak_osc (i : ℤ) (n : ℕ) (f : ℤ → ℝ) :
    peakBin i n f - f i ≤ shortOsc n i f := by
  obtain ⟨j,hj,he⟩ := peak_is_max i n f
  rw [he]
  exact (le_abs_self _).trans (Finset.le_sup' (f:=fun j => |f (i+j)-f i|) hj)

lemma in_bin {j : ℤ} {R : ℝ} (hR : 0 ≤ R) :
    j ∈ Finset.Icc (-(⌊R⌋₊:ℤ)) ⌊R⌋₊ ↔ |(j:ℝ)| ≤ R := by
  rw [Finset.mem_Icc,← abs_le,← Int.natCast_natAbs,Int.ofNat_le,Nat.le_floor_iff hR]
  simp

lemma bin_least {s t : Time} (hst : s ≤ t) {n : Counts} (hn : good n)
    {R : ℝ} (hR : 0 ≤ R) (i : ℤ) (v : ℝ) :
    IsLeast {x | ∃ p, path n (pre t) (pre s) p ∧ |(p.start:ℝ) - i| ≤ R ∧ x = cost v p}
      (v * ((t:ℝ)-s) - peakBin i ⌊R⌋₊ (fun j => score 1 n full j ⟨(s,t),hst⟩ .output 0)) := by
  let f := fun j => score 1 n full j ⟨(s,t),hst⟩ .output 0
  have mx (j : ℤ) : IsGreatest {r | ∃ p, path n (pre t) (pre s) p ∧ p.start = j ∧
      r = pay p} (f j) := by
    obtain ⟨q,hq,hh⟩ := cont_max hn (span_pre hst) j
    rw [continuation_eq hn hst] at hq
    unfold f
    rw [WithBot.coe_eq_coe.mp hq]
    exact hh
  have duration (p : History) (hp : path n (pre t) (pre s) p) : p.duration = (t:ℝ)-s := by
    rw [History.duration,hp.2.1,hp.2.2]
    change -(s:ℝ) - -(t:ℝ) = _
    ring
  constructor
  · obtain ⟨j,hj,he⟩ := peak_is_max i ⌊R⌋₊ f
    obtain ⟨p,hp,hi,hv⟩ := (mx (i+j)).1
    refine ⟨p,hp,?_,?_⟩
    · simpa [hi] using (in_bin hR).mp hj
    · rw [cost,duration p hp,he,hv]
  · rintro _ ⟨p,hp,hi,rfl⟩
    rw [cost,duration p hp]
    apply sub_le_sub_left
    have hj : p.start-i ∈ Finset.Icc (-(⌊R⌋₊:ℤ)) ⌊R⌋₊ := (in_bin hR).mpr (by simpa using hi)
    have he := le_peak (i:=i) f hj
    rw [add_sub_cancel] at he
    exact ((mx p.start).2 ⟨p,hp,rfl,rfl⟩).trans he

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Loss
