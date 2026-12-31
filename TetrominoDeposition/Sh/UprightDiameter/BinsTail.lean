/-
Le Chen. I10h IV.3, part A. From I9a to one tail for each level, and from the levels to
one local error with an exponential moment. Book, Chapter 20. Adapts Shells.Diameter.BinsTail
and BinsCanonical.
-/
module

public import TetrominoDeposition.Sh.UprightDiameter.BinsExcess
public import TetrominoDeposition.Shells.Diameter.Levels

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Priced

open Cell (AxisZ)
open Graphical (Counts Clocks Time good)
open Shells
open Shells.Variables (Scales)
open Shells.Diameter (levels levelVar levelVar_meas levelVar_congr one_le_levelVar levelBound)
open Anchor (pre axis)

universe u

theorem bins_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → AxisZ} {S : Scales} {v C s t₁ : ℝ}
    (hf : Measurable f) (hr : ∀ᵐ ω ∂P, RegularAxis (f ω))
    (hC : 0 < C) (hs : 0 < s) (h₁ : S.t₀ ≤ t₁)
    (ht : ∀ t, t₁ ≤ t → ∀ a z : ℝ, ∀ n : ℕ,
      P.real {ω | Excess (S.B t) v (S.W t) a t z (n+1) (f ω)} ≤ C * Real.exp (-(2*s*(n+1)))) :
    Bins P f S v := by
  have hq : 0 < 1 - Real.exp (-s) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs))
  have hK : 0 < levelBound C s := by unfold levelBound; positivity
  refine ⟨s,levelBound C s,t₁,hs,hK,h₁,fun t h a z => ?_⟩
  choose A hA using fun n : ℕ => excess_reader (S.B t) v (S.W t) a t z (n+1)
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have htail (n : ℕ) : (P.map f).real (A n) ≤ C * Real.exp (-(2*s*(n+1))) := by
    refine le_trans (le_of_eq ?_) (ht t h a z n)
    rw [map_measureReal_apply hf (hA n).1]
    refine measureReal_congr ?_
    filter_upwards [hr] with ω hω using (hA n).2 _ hω
  obtain ⟨hi,hb,hae⟩ := levels (fun n => (hA n).1) hC hs htail
  refine ⟨levelVar s A,levelVar_meas s fun n => (hA n).1,?_,hi,hb,?_⟩
  · intro X Y hX hY hXY
    refine levelVar_congr s fun n => ((hA n).2 X hX).trans (Iff.trans ?_ ((hA n).2 Y hY).symm)
    exact excess_iff fun r hr k =>
      hXY (a+r) ⟨by linarith only [hr.1],by linarith only [hr.2]⟩ k (mem_univ _)
  · filter_upwards [ae_of_ae_map hf.aemeasurable hae,hr] with ω hω hreg
    refine ⟨zero_le_one.trans (one_le_levelVar hs A _),fun p hp hz => ?_⟩
    have := hω (|(p.displacement:ℝ)| / (2*S.W t) - cost v p / S.B t)
      fun n hn => ((hA n).2 _ hreg).mpr ⟨p,hp,hz,hn⟩
    linarith only [this]

/-- A bad history up to time zero is a large value of the search from its
start, with the whole duration and with output at its finish. -/
lemma excess_event (paths : UprightPaths.{u}) {n : Counts} (hn : good n) {b v z u : ℝ}
    (hb : 0 < b) {t : Time} (h : Excess b v (b^2) (-(t:ℝ)) t z u (axis n)) :
    ∃ s : Time, s ≤ t ∧ ∃ y ∈ {i : ℤ | (i:ℝ) ∈ Ico z (z+b^2)}, ∃ (x : ℤ) (q : ℝ),
      best (3/4) n full s t x y = ↑q ∧
      u*b < q - ((t:ℝ)-s)*v + |(x:ℝ)-y|/(2*b) := by
  obtain ⟨p,hp,hz,hu⟩ := h
  have hd : p.duration = t := Diameter.panel_duration hp
  have hp' : Anchor.path n (pre t) (pre 0) p := by
    simpa only [Diameter.panel,neg_add_cancel,Anchor.path,pre,NNReal.coe_zero,neg_zero] using hp
  have hs : Anchor.Span (pre t) (pre 0) :=
    ⟨.inl rfl,.inl rfl,Selected.before_mono (neg_le_neg (NNReal.coe_le_coe.mpr bot_le)),
      (Diameter.splice_before_lt_after _).le⟩
  have hq : ∃ q : ℝ, best (3/4) n full 0 t p.finish p.start = ↑q ∧ pay p ≤ q := by
    rw [← ((paths.agreement n hn).2 0 t bot_le p.start).2.1 p.finish]
    rcases (paths.maxima n hn _ _ hs).1 p.finish p.start 0 with h|⟨q,_,_,_,he,_,hm⟩
    · exact (h.2.2 ⟨p,hp',rfl,rfl⟩).elim
    · exact ⟨_,he,hm p hp' rfl rfl⟩
  obtain ⟨q,he,hq⟩ := hq
  refine ⟨0,bot_le,p.start,hz,p.finish,q,he,?_⟩
  have h1 := mul_lt_mul_of_pos_right hu hb
  have h2 : (|(p.displacement:ℝ)|/(2*b^2) - cost v p/b)*b =
      |(p.displacement:ℝ)|/(2*b) - cost v p := by field_simp
  rw [h2,cost,hd,History.displacement,Int.cast_sub] at h1
  rw [NNReal.coe_zero,sub_zero]
  linarith only [h1,hq]

end TetrominoDeposition.Sh.Upright.Priced
