/-
Le Chen. T:sh-order, I4a, following SQ1 Q4d. The positive maximum on the closed interval.
Book, Chapter 20. Adapted from Sh/Scales/BlockRise.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.BlockFine

public import TetrominoDeposition.Ages.TailMomentPower

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Mult

open Graphical
open Cell hiding later

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B l C c z V D h : ℝ} {F : Finset ℤ}

variable {w b : ℝ}

def top (t : Time) (w v : ℝ) (X : AnchorField) :=
  sSup ((fun y : ℤ => max (flat t y X - t*v) 0) '' {y : ℤ | |(y:ℝ)| ≤ w})

lemma top_spec (hw : 0 ≤ w) (X : AnchorField) :
    IsGreatest ((fun y : ℤ => max (flat t y X - t*v) 0) ''
      {y : ℤ | |(y:ℝ)| ≤ w}) (top t w v X) := by
  have he : {y : ℤ | |(y:ℝ)| ≤ w} = (box w : Set ℤ) := by ext; simp [box_mem]
  have hs : {y : ℤ | |(y:ℝ)| ≤ w}.Nonempty := ⟨0,by simpa using hw⟩
  exact (hs.image _).isGreatest_csSup ((he.symm ▸ (box w).finite_toSet :
    {y : ℤ | |(y:ℝ)| ≤ w}.Finite).image _)

lemma top_nn (hw : 0 ≤ w) (X : AnchorField) : 0 ≤ top t w v X :=
  (le_max_right _ _).trans ((top_spec hw X).2 ⟨0,by simpa using hw,rfl⟩)

lemma top_gt (hw : 0 ≤ w) (hb : 0 ≤ b) (X : AnchorField) :
    b < top t w v X ↔ X ∈ high t (b + t*v) (box w) := by
  constructor
  · intro he
    obtain ⟨y,hy,h⟩ := (top_spec (t := t) (v := v) hw X).1
    rw [← h] at he
    exact ⟨y,box_mem.mpr hy,lt_sub_iff_add_lt.mp ((lt_max_iff.mp he).resolve_right hb.not_gt)⟩
  · rintro ⟨y,hy,h⟩
    exact lt_of_lt_of_le (lt_max_of_lt_left (lt_sub_iff_add_lt.mpr h))
      ((top_spec hw X).2 ⟨y,box_mem.mp hy,rfl⟩)

lemma top_m (hw : 0 ≤ w) : Measurable (top t w v) := by
  apply measurable_of_Ioi
  intro b
  rcases le_or_gt 0 b with hb|hb
  · rw [show top t w v ⁻¹' Ioi b = high t (b + t*v) (box w) from
      Set.ext (top_gt hw hb)]
    exact high_m _ _ _
  · rw [eq_univ_of_forall (fun X => (show X ∈ top t w v ⁻¹' Ioi b from
      hb.trans_le (top_nn hw X)))]
    exact MeasurableSet.univ

lemma box_width (w : ℝ) : narrow (box w) (2*w) := by
  intro i hi j hj
  linarith only [(abs_le.mp (box_mem.mp hi)).2,(abs_le.mp (box_mem.mp hj)).1]

lemma rise_norm (I : AnchorLayer.{u}) (H : Clocks P N) (hw : 0 ≤ w) (hb : 0 < b)
    (hD : 0 < D) (hb' : tailFactor 1 1 2 * b^2 ≤ 1/64)
    (ht : ∀ z : ℝ, 1 ≤ z → P.real (field N ⁻¹' high t (z*(b*D) + t*v) (box w)) ≤
      Real.exp (-z)) :
    Real.sqrt (∫ ω, (rise (N ω) t w v)^2 ∂P) ≤ D/8 := by
  let f := fun ω => top t w v (field N ω)
  have hm : AEMeasurable f P := (top_m hw).comp_aemeasurable ((fields I H).2.1 0).aemeasurable_snd
  have hn : ∀ᵐ ω ∂P, 0 ≤ f ω := Eventually.of_forall fun _ => top_nn hw _
  have hp : ∀ z : ℝ, 1 ≤ z → P.real {ω | z*(b*D) < f ω} ≤ 1 * Real.exp (-1*z) := by
    intro z hz
    rw [neg_mul,one_mul,one_mul]
    exact le_trans (measureReal_mono fun ω hω => (top_gt hw
      (mul_nonneg (zero_le_one.trans hz) (mul_pos hb hD).le) (field N ω)).mp hω) (ht z hz)
  have h := (tail_power hm hn one_pos (mul_pos hb hD) hp 2).2
  change Real.sqrt (∫ ω, f ω ^ 2 ∂P) ≤ D/8
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,h.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hb' (sq_nonneg D)]

end TetrominoDeposition.Sh.UprightScales.Mult
