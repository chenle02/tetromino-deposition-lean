/-
Le Chen. A common upper tail for one interval of ring starts. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalReturn.Rewards
public import TetrominoDeposition.Ring.ConditionalExit.Band
public import TetrominoDeposition.Ring.Lift.Closure

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring.Returns

open Graphical Lift

universe ν

variable {Ω : Type ν} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval}
  {L : ℕ} [NeZero L] {s : Time} {B : ℝ → ℝ} {v t₀ A c u : ℝ}

/-- The comparison uses every integer lift in the bin, with no distance restriction.
On the line, a strict excess violates the penalty even at zero displacement. -/
lemma upper (hL : 3 ≤ L) (hα : 0 < (α : ℝ)) (hm : MarkedClocks α P N M)
    (hv : v = Cell.velocity P N (Cell.marks ∘ M) 0)
    (hp : Box.fullPenalty P N M v B t₀ A c) (hs : t₀ ≤ (s : ℝ))
    (hb : 0 < B (s : ℝ)) (z : ℝ) (hu : 1 ≤ u) :
    P.real {ω | ∃ x : ℤ, |(x : ℝ) - z| ≤ (B (s : ℝ))^2 ∧
      u * B (s : ℝ) < run (word L (N ω) (M ω) s) 0 (x : ZMod L) - v * (s : ℝ)} ≤
        A * Real.exp (-(c*u)) := by
  let b := B (s : ℝ)
  let I := exitStarts z (b^2)
  let a := u*b + v*(s : ℝ)
  let G := {ω | onRing L s (I,0,0) a (N ω) (M ω)}
  let F := {ω | onLine s (I,0,0) a (N ω) (M ω)}
  have hcomp : P G ≤ P F := by
    unfold G F a
    rw [hv]
    exact ((Lift.comparison.{ν} α hα).2 Ω P N M hm L hL I s (u*b) 0 0 le_rfl).2.2.2.2
  have hreal : P.real G ≤ P.real F := ENNReal.toReal_mono (measure_ne_top P _) hcomp
  refine le_trans (measureReal_mono ?_ (measure_ne_top P G))
    (hreal.trans (le_trans (measureReal_mono ?_ (measure_ne_top P _)) (hp s hs z u hu)))
  · rintro ω ⟨x,hx,hh⟩
    have hw := (ring_height hL (N ω) (M ω) s x a).mpr (lt_sub_iff_add_lt.mp hh)
    obtain ⟨y,p,hp',⟨hy,hvisit⟩,hwin⟩ := hw
    have hyx : y = x := List.mem_singleton.mp hy
    subst y
    exact ⟨x,p,hp',⟨(Escape.exitStarts_iff _ _ _).mpr hx,hvisit⟩,hwin⟩
  · rintro ω ⟨x,⟨cs,y,q⟩,hr,⟨hx,_⟩,hq⟩
    refine ⟨x,y,q,cs,(Escape.exitStarts_iff _ _ _).mp hx,hr,?_⟩
    intro hbound
    unfold Box.bound at hbound
    rw [NNReal.coe_zero,sub_zero] at hbound
    have hd : 0 ≤ 1 / (2 * B (s : ℝ)) * |(x : ℝ) - y| :=
      mul_nonneg (div_nonneg zero_le_one (mul_nonneg zero_le_two hb.le)) (abs_nonneg _)
    have hhigh : u * B (s : ℝ) < (q : ℝ) - v * (s : ℝ) := lt_sub_iff_add_lt.mpr hq
    exact hhigh.not_ge (hbound.trans (sub_le_self _ hd))

end TetrominoDeposition.Ring.Returns
