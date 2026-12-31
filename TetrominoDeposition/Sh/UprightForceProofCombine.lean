/-
Le Chen. T:sh-order, I10f. Association of all the panel losses with exclusion of a cheap
exit. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceProofExit
public import TetrominoDeposition.Sh.UprightForceProofTotal
public import TetrominoDeposition.Sh.UprightForceProofViews

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

open LocalBox (loss_iff candidates candidates_meas)
open Anchor (axis)
open Repetition (copies negative_path lift_snd)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {x s t v l r p : ℝ} {m : ℕ} {I J : Set ℤ}

lemma combine (assoc : AssociatedClocks.{u}) (box : BoxLaws.{u}) (hn : Clocks P N)
    (ht : 0 < t) (hs : 0 < s) (hu : x+t ≤ 0) (hm : m*s = t) (hl : r < m*l)
    (hp : 0 < p)
    (h₀ : 1/2 ≤ P.real {ω | N ω ∉ escape v r (before x) (before (x+t)) I J})
    (h₁ : ∀ j : Fin m, p ≤ P.real {ω |
      boxLoss v l (before (x+j.val*s)) (before (x+j.val*s+s)) J univ (N ω)}) :
    1/2 * p^m ≤ P.real {ω | boxLoss v r (before x) (before (x+t)) I univ (N ω)} := by
  let E : Option (Fin m) → Set Counts
    | none => (escape v r (before x) (before (x+t)) I J)ᶜ
    | some j => (candidates v l (before (x+j.val*s)) (before (x+j.val*s+s)) J univ univ)ᶜ
  have hem (j : Option (Fin m)) : MeasurableSet (E j) := by
    cases j with
    | none => exact (escape_meas _ _ _ _ _ _).compl
    | some j => exact (candidates_meas _ _ _ _ _ _ _).compl
  have ha := assoc Ω P N hn (Option (Fin m)) false E hem (by
    rintro (_|j) n n' hh
    · exact fun h h' => h (escape_grows (panel_before ht hu).1 hh h')
    · have hab := (subpanel hs (by rwa [hm] : x+m*s ≤ 0) j).1
      exact fun h => (loss_iff hh.1).mpr
        ((box.monotone _ _ _ _ hab J univ n n' hh).2 ((loss_iff hh.2.1).mp h)))
  rw [Fintype.prod_option] at ha
  have hj (j : Fin m) : p ≤ P.real {ω | N ω ∈ E (some j)} := by
    refine (h₁ j).trans_eq (measureReal_congr ?_)
    filter_upwards [Graphical.regular_ae hn] with ω hω
    exact (loss_iff hω).symm
  have prod : p^m ≤ ∏ j : Fin m, P.real {ω | N ω ∈ E (some j)} := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => hp.le) (fun j _ => hj j)
  refine ((mul_le_mul h₀ prod (by positivity) measureReal_nonneg).trans ha).trans
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [Graphical.regular_ae hn] with ω hω he q hq hi _
  by_contra! hbad
  have hc : q.Confined none J := by
    by_contra ho
    exact he none ((escape_iff hω).mpr ⟨q,hq,hi,hbad,ho⟩)
  have hq' : path (N ω) (before x) (before (x+m*s)) q := by rwa [hm]
  exact hbad.not_gt (hl.trans_le (total_cost hs hq' hc
    fun j => (loss_iff hω).mp (he (some j))))

lemma same_loss (hn : Clocks P N) {e : Time} {a b : Layer} (hab : panel e 1 t a b) (ht : 0 < t) :
    let y := -((e:ℝ)+t)
    P.real {ω | boxLoss v r a b I univ (N ω)} =
      P.real {ω | boxLoss v r (before y) (before (y+t)) I univ (N ω)} := by
  intro y
  rw [loss_prob hn hab ht,← lift_snd (P := P)
    {ω | boxLoss v r (before y) (before (y+t)) I univ (N ω)}]
  apply measureReal_congr
  apply Eventually.of_forall
  intro w
  have hxy : (axis (N w.2)).2 = (copies N w).2 := rfl
  have hu : y+t ≤ 0 := by unfold y; linarith [NNReal.coe_nonneg e]
  exact ⟨fun H p hp hi _ => H p (negative_path hxy hu hp) hi,
    fun H p hp hi => H p (negative_path hxy.symm hu hp) hi (fun _ _ => mem_univ _)⟩

end TetrominoDeposition.Sh.Upright.Forcing
