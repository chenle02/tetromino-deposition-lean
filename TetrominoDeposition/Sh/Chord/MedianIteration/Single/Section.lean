/-
Le Chen. P:sh-chord A4b. One refreshed child with the exterior held fixed. The restricted
score uses all marks and the visit event uses the common optimizer. Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Single.Estimate
public import TetrominoDeposition.Sh.Chord.MedianIteration.Refresh
public import TetrominoDeposition.Sh.Chord.MedianIteration.Avoiding.Selector

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Marked

open Graphical Cell
open Cell.Chord (SlideList rampTail ramp_meas recordScore stripDiff inStrip takeRows
  wholeRow rowLower rowLower_meas rowLower_sees stripDiff_meas stripDiff_bound row_mem)

namespace Single

variable {μ : Measure Mark} {ρ : Measure Film}
  [IsProbabilityMeasure ρ] {T a l : Time} {v : SlideList} {ν u m z q B : ℝ}
  {side : Bool} {W : ℕ} {i : ℤ} {pick : Pick}

def rawRamp (T : Time) (u : ℝ) (side : Bool) (m z q : ℝ) (x : Catalogue) :=
  rampTail side m z q (readScores x 0 (initialWindow T) .output u).1

lemma raw_meas (T : Time) (u : ℝ) (side : Bool) (m z q : ℝ) :
    Measurable (rawRamp T u side m z q) := by
  have hp : Measurable (fun s : ScoreField => (s 0 (initialWindow T) .output u).1) :=
    measurable_id.eval.eval.eval.eval.fst
  exact (ramp_meas side m z q).comp (hp.comp scores_meas)

lemma raw_exact {x : Catalogue} (hx : good x.1) (hd : exactDepth x.1) :
    rawRamp T u side m z q x = rampTail side m z q (recordScore T u x) := by
  have h : readScores x = scores x.1 x.2 := scores_eq hx hd _
  rw [rawRamp, h]
  rfl

/-- If the given maximizing route avoids the halo, the floor can only
raise its value. Hence a strict positive residual forces a visit. -/
lemma positive_visit {f : Film} (hg : good (frames f)) (hd : exactDepth (frames f))
    (hp : pay .output u (pick f).2 = recordScore T u (tape f)) (d : ℝ)
    (hpos : floorRamp T a l ν W i u side m z q (tape f) d < rawRamp T u side m z q (tape f)) :
    f ∈ visit T a l ν W i pick := by
  intro hclear
  have h := floorRamp_bounds T a l ν W i u side m z q (x:=tape f) hg hd d
  rw [raw_exact (x:=tape f) hg hd] at hpos
  exact hpos.not_ge ((le_max_right _ _).trans_eq (h.2.2 (pick f) hp hclear).symm)

/-- Fix the exterior. The avoiding score gives a measurable event on the record
space, contained almost surely in the visit event of the selected path. -/
lemma sectionBound (hc : Inputs μ ρ frames flags) {f : Film}
    {w D : Film → ℝ} {V : Catalogue → ℝ}
    (hB : 0 ≤ B) (hw : 0 ≤ w f ∧ w f ≤ 1)
    (hwi : ∀ᵐ g ∂ρ, w (refreshChild a l v f g) = w f) (hV : Measurable V)
    (hb : ∀ᵐ x ∂ρ.map tape, |V x| ≤ 2*B)
    (hr : ∀ᵐ g ∂ρ, D (refreshChild a l v f g) = stripDiff (ρ.map tape) W V i (tape g)) :
    let X := refreshChild a l v f
    let R := readChild a l v f
    let G := rampReader T u side m z q
    let E := visit T a l ν W i pick
    let S := (inStrip W i)ᶜ
    let A := E.indicator (fun h => w h * |D h|)
    Integrable (A ∘ X) ρ →
    MemLp (G ∘ X) 2 ρ →
    (∀ᵐ g ∂ρ, good (frames (X g)) ∧ exactDepth (frames (X g))) →
    (∀ᵐ g ∂ρ, pay .output u (pick (X g)).2 = recordScore T u (tape (X g))) →
    (∀ᵐ p ∂ρ.prod ρ,
      let x := R (tape p.1)
      let y := R (takeRows S (tape p.1) (tape p.2))
      ∀ j t, t ∈ Ioc 0 T → t ∉ halo T a l ν W i j → ∀ k g, j-k ∈ footprint g →
        (fires x.1 x.2 k t g ↔ fires y.1 y.2 k t g)) →
    |∫ g, G (X g) * (w * D) (X g) ∂ρ| ≤
      2*B * (∫ g, A (X g) ∂ρ) +
      8*B * ∫ p : Film × Film, max (|G (X p.1) - G (X (spliceRows S p))| - B) 0 ∂ρ.prod ρ := by
  intro X R G E S A hA hG hgood hp he
  let ρ₀ := ρ.map tape
  have ht : MeasurePreserving tape ρ ρ₀ := ⟨tape_meas, rfl⟩
  have hμ : IsProbabilityMeasure ρ₀ :=
    (Measure.isProbabilityMeasure_map_iff tape_meas.aemeasurable).mpr inferInstance
  have hi : iIndepFun wholeRow ρ₀ := film_rows_indep hc
  let Y := rawRamp T u side m z q ∘ R
  have hR : Measurable R := readChild_meas a l v f
  have hy : Measurable Y := (raw_meas T u side m z q).comp hR
  have read (g : Film) : tape (X g) = R (tape g) := refreshChild_tape a l v f g
  have eqG (g : Film) : G (X g) = Y (tape g) :=
    congrArg (rawRamp T u side m z q) (read g)
  have hY : MemLp Y 2 ρ₀ := by
    rw [← ht.map_eq, memLp_map_measure_iff hy.aestronglyMeasurable ht.measurable.aemeasurable]
    exact hG.ae_eq (Eventually.of_forall eqG)
  let d := fun x => rowLower ρ₀ S Y x - B
  let J := fun x => floorRamp T a l ν W i u side m z q (R x) (d x)
  let e := {x | J x < Y x}
  have hj : Measurable J := (floorRamp_meas T a l ν W i u side m z q).comp
    (hR.prodMk ((rowLower_meas ρ₀ S hy).sub measurable_const))
  have hx : ∀ᵐ g ∂ρ, good (R (tape g)).1 ∧ exactDepth (R (tape g)).1 := by
    filter_upwards [hgood] with g hg
    rw [← read]
    exact hg
  have bound : ∀ᵐ g ∂ρ, d (tape g) ≤ J (tape g) ∧
      J (tape g) ≤ max (d (tape g)) (Y (tape g)) := by
    filter_upwards [hx] with g hg
    have h := floorRamp_bounds T a l ν W i u side m z q hg.1 hg.2 (d (tape g))
    unfold Y
    rw [comp_apply, raw_exact hg.1 hg.2]
    exact ⟨h.1,h.2.1⟩
  have same : ∀ᵐ p ∂ρ.prod ρ, J (takeRows S (tape p.1) (tape p.2)) = J (tape p.1) := by
    have hf : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
    filter_upwards [he, hf.quasiMeasurePreserving.ae hx,
      (splice_mp hc S).quasiMeasurePreserving.ae hx] with p h h₁ h₂
    rw [spliceRows_tape] at h₂
    dsimp only [J,d]
    rw [rowLower_sees ρ₀ S Y (tape p.1) (tape p.2)]
    exact (floorRamp_same T a l ν W i u side m z q h₁.1 h₁.2 h₂.1 h₂.2 h _).symm
  have included : ∀ᵐ g ∂ρ, tape g ∈ e → X g ∈ E := by
    filter_upwards [hgood,hp] with g hg hpay
    intro hpos
    apply positive_visit (side:=side) (m:=m) (z:=z) (q:=q) hg.1 hg.2 hpay (d (tape g))
    rw [read]
    exact hpos
  have hd := stripDiff_meas ρ₀ W hV i
  have hD := (row_mem hd (stripDiff_bound hi W hb i)).integrable one_le_two
  have price := estimate ht hi hB hy hY hV hb hj W i bound same (w f) hw.1 hw.2
  refine transfer ht hy hd (measurableSet_lt hj hy) hD
    (fun g => G (X g) * (w * D) (X g)) (A ∘ X)
    (fun p => max (|G (X p.1) - G (X (spliceRows S p))| - B) 0) ?_ hA hB ?_ ?_ price
  · filter_upwards [hwi, hr] with g ew ed
    rw [Pi.mul_apply, eqG, ew, ed, mul_left_comm]
  · filter_upwards [hwi,hr,included] with g ew ed incl
    change w f * e.indicator _ (tape g) ≤ A (X g)
    unfold A
    by_cases h : tape g ∈ e
    · rw [indicator_of_mem h, indicator_of_mem (incl h), ew, ed]
    rw [indicator_of_notMem h, mul_zero]
    by_cases h' : X g ∈ E
    · rw [indicator_of_mem h', ew]
      exact mul_nonneg hw.1 (abs_nonneg _)
    rw [indicator_of_notMem h']
  · intro p
    rw [eqG, eqG, spliceRows_tape]

end Single

end TetrominoDeposition.Sh.Link.Marked
