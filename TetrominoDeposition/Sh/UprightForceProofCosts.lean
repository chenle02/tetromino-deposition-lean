/-
Le Chen. T:sh-order, I10f. The simultaneous comparison on the ordinary two-sided axis.
Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceTarget
public import TetrominoDeposition.Sh.UprightRepeatProofSampling
public import TetrominoDeposition.Sh.UprightTiltedProofTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

open PanelShift
open Ordinary (Estimate)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {S : Scales} {g : ℝ → ℝ}

def Costs (P : Measure Ω) (f : Ω → AxisZ) (S : Scales) (v : ℝ → ℝ) : Prop :=
  ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ ε : ℝ, ε ∈ Ioo (0:ℝ) (1/4) →
    ∃ (F : Shape) (C : ℝ) (k : ℕ), F.Valid S v B₀ ∧ 1 ≤ C ∧ 1 ≤ k ∧
      ∀ T : ℝ, S.t₀ ≤ T → ∀ a : ℝ, ∀ y : ℤ, ∀ u : ℝ, 1 ≤ u →
        P.real {ω | ¬ Estimate S (v 0) F ε C k a T y u (f ω)} ≤ C * Real.exp (-u)

lemma slide_estimate {F : Shape} {v ε C a T y u : ℝ} {k : ℕ} {n : Counts} {X : AxisZ}
    (ha : Slab.Aligned n X (a+T+1))
    (h : Estimate S v F ε C k (-(↑(1:Time)+T)) T y u (Anchor.axis n)) :
    Estimate S v F ε C k a T y u X := by
  let r := a+T+1
  rw [NNReal.coe_one] at h
  constructor
  · intro p hp hl hu he
    have hx : p.Across X none p.first p.last := ⟨hp,rfl,rfl⟩
    have hq := ha.pull (by linarith) hx
    change (carry (-r) p).Across _ _ _ _ at hq
    rw [← Slab.carry_cost (-r)]
    refine h.instant _ hq.1 ?_ ?_ ?_
    · change -(1+T) ≤ time p.first + -r; unfold r; linarith
    · change time p.last + -r ≤ -(1+T)+T; unfold r; linarith
    · change time p.first + -r = time p.last + -r; rw [he]
  · intro c d hc hd hl hu hcd i j
    have hl' : -(1+T) ≤ time (slide (-r) c) := by
      change -(1+T) ≤ time c + -r; unfold r; linarith
    have hu' : time (slide (-r) d) ≤ -(1+T)+T := by
      change time d + -r ≤ -(1+T)+T; unfold r; linarith
    have hcd' : time (slide (-r) c) < time (slide (-r) d) := add_lt_add_left hcd _
    have he : time (slide (-r) d) - time (slide (-r) c) = time d - time c :=
      add_sub_add_right_eq_sub _ _ _
    obtain ⟨low,up⟩ := h.positive _ _ (HistoryJoin.slide_layer hc) (HistoryJoin.slide_layer hd)
      hl' hu' hcd' i j
    rw [he] at low up
    constructor
    · intro p hp
      rw [← Slab.carry_cost (-r)]
      exact low _ ⟨ha.pull (by linarith) hp.1,hp.2.1,(Slab.carry_finish _ _).trans hp.2.2⟩
    · intro hq hk
      obtain ⟨p,hp,hh⟩ := up hq hk
      obtain ⟨q,hq,hs,hf,hr⟩ := ha.push (a := c) (b := d) (x := i) (y := j) (v := v)
        (by linarith) ⟨p,hp.1,hp.2.1,hp.2.2,hh⟩
      exact ⟨q,⟨hq,hs,hf⟩,hr⟩

theorem costs (paths : UprightPaths.{u}) (h : Dual.Standing S g) (hw : Slab.World P f)
    (hc : SlabCosts.{u} S g) : Costs P f S g := by
  obtain ⟨B₀,hB,hsmall⟩ := Ordinary.smaller h
  refine ⟨B₀,hB,?_⟩
  intro ε hε
  obtain ⟨q,l,C,k,hcone,hC,hk,hprob⟩ := hc ε hε
  obtain ⟨F,hF,hq,hl⟩ := hsmall q l hcone
  refine ⟨F,C,k,hF,hC,hk,?_⟩
  intro T hT a y u hu
  apply hw.use_slab paths (hprob 1 T y u (h.physical.t₀_ge.trans hT) hu) (a+T+1)
  intro n ω hn ha hcmp
  exact slide_estimate ha (Ordinary.estimate paths.geometry h hcone hF hq hl
    (by linarith [hε.2]) hn hcmp)

end TetrominoDeposition.Sh.Upright.Forcing
