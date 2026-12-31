/-
Le Chen. I10h IV.3, part A: BinsFromTails. Book, Chapter 20. The panel ending at a+t is
read on the one-sided axis given by Transport at that time.
-/
module

public import TetrominoDeposition.Sh.UprightDiameter.BinsTail

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Priced

open Graphical (Time)
open Shells

universe u

/-- A. The one-bin penalty, from the upper test of I9a over one bin. -/
theorem binsFromTails : BinsFromTails.{u} := by
  intro transport paths S g hS htail Ω _ P _ N hN
  obtain ⟨C,c,t₀,hC,hc,ht₀,tail⟩ := htail
  have hf : Measurable (sample N) := (Trace.Meet.axis_meas hN).prodMap (Trace.Meet.axis_meas hN)
  have hr : ∀ᵐ w ∂P.prod P, RegularAxis (sample N w) :=
    (Trace.Meet.axis_support hN).mono fun _ h => h.1
  refine bins_of_tail (t₁ := max S.t₀ t₀) (C := C) (s := c/2) hf hr hC (half_pos hc)
    (le_max_left _ _) fun t ht a z n => ?_
  have ht' : t₀ ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := zero_lt_one.trans_le (ht₀.trans ht')
  have hB : 0 < S.B t := hS.pos t ht0
  obtain ⟨M,hM,hm⟩ := transport paths Ω P N hN (a+t)
  let J : Set ℤ := {i | (i:ℝ) ∈ Ico z (z + S.B t^2)}
  have hJ : ∀ i ∈ J, ∀ j ∈ J, |(i:ℝ)-j| ≤ 2*S.B t^2 := by
    intro i hi j hj
    have h0 := sq_nonneg (S.B t)
    rw [abs_le]
    constructor
    · linarith only [hi.1,hj.2,h0]
    · linarith only [hi.2,hj.1,h0]
  have h := (tail (Ω × Ω) (P.prod P) M hM ⟨t,ht0.le⟩ ht' (n+1)
    (le_add_of_nonneg_left n.cast_nonneg)).1 J hJ
  rw [show 2*(c/2)*((n:ℝ)+1) = c*(n+1) by ring]
  refine le_trans ?_ h
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hm] with w hw hE
  refine excess_event paths hw.1 (t := ⟨t,ht0.le⟩) hB ((excess_iff ?_).mp hE)
  intro s hs k
  have hs' : s < t := hs.2
  have he := hw.2 (a+s) (by linarith only [hs']) k
  rwa [show a+s+-(a+t) = -t+s by ring] at he

end TetrominoDeposition.Sh.Upright.Priced
