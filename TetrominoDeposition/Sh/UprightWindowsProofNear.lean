/-
Le Chen. T:sh-order, I12e. Agreement of normalized option scores. Adapted from
Exchange.WindowsNear. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofOptions

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Exchange.Windows (restrict_twice after_before zero_after layer_some runs_iff
  layer_before before_iff)

universe u

variable {s s' : System} {V : Pair} {A : Bool → ℝ} {H L t e β : ℝ} {J : Bool} {i y : ℤ}

/-- The normalized arrivals at the cut, with a price. -/
def level (s : System) (β : ℝ) (J : Bool) (i : ℤ) : WithBot ℝ :=
  arr s J i + ((β - best s J:ℝ):WithBot ℝ)

lemma level_le (paths : UprightPaths.{u}) (h : Match s s' V L A H) (ht : -(5*L) ≤ t - β) (hs : Step i y e) :
    level s β J i + ((e + cont s y:ℝ):WithBot ℝ) ≤
      max (level s' β J i + ((e + cont s' y:ℝ):WithBot ℝ)) (t:WithBot ℝ) := by
  obtain ⟨o,ho,q,hq,rfl,rfl,rfl⟩ := step_path hs
  unfold level
  cases k : arr s J q.start with
  | bot => simp
  | coe v =>
    rw [← WithBot.coe_add,← WithBot.coe_add]
    rcases le_or_gt (v+(β-best s J)+(pay q+cont s q.finish)) t with hv | hv
    · exact (WithBot.coe_le_coe.mpr hv).trans (le_max_right _ _)
    refine le_trans ?_ (le_max_left _ _)
    obtain ⟨p,c,hp,he,hr⟩ := option_build paths h.good (hq _) k
    obtain ⟨p',c',hp',hle,hr'⟩ := h.normalized paths ho hp (by linarith)
    obtain ⟨ha,hb,la,ta,tb,lb⟩ := h.fits
    obtain ⟨_,_,la',_,_,lb'⟩ := h.fits'
    have l1 : V.a ≤ before 0 := earlier ta
    have l2 : Shells.after 0 ≤ V.b := earlier tb
    have hsame : p'.restrict (before 0) (Shells.after 0) = q := by
      obtain ⟨⟨v1,f1,g1⟩,-⟩ := runs_iff.mp hp
      obtain ⟨⟨v2,f2,g2⟩,-⟩ := runs_iff.mp hp'
      have b1 : p.first ≤ V.a := f1 ▸ la
      have b2 : p'.first ≤ V.a := f2 ▸ la'
      have d1 : V.b ≤ p.last := g1 ▸ lb
      have d2 : V.b ≤ p'.last := g2 ▸ lb'
      rw [← restrict_twice v2 (layer_some _ ha) (layer_some _ hb) b2 l1 zero_after.le l2 d2,hr',
        restrict_twice v1 (layer_some _ ha) (layer_some _ hb) b1 l1 zero_after.le l2 d1,hr]
    have hz := option_le paths h.good' hp'
    have e1 : p'.site (before 0) = q.start := congrArg History.start hsame
    have e2 : p'.site (Shells.after 0) = q.finish := by
      obtain ⟨⟨v2,f2,g2⟩,-⟩ := runs_iff.mp hp'
      have := ((CuttingPlanarity.cutting s'.axis).1 p' o v2 (before 0) (Shells.after 0)
        (layer_before _ _) (.inr (.inl rfl))
        ⟨f2 ▸ before_iff.mpr (by linarith [h.good'.time.1]),zero_after.le,
          g2 ▸ after_before.mpr (rest_pos h.good')⟩).2 (Shells.after 0) ⟨zero_after.le,le_rfl⟩
      rw [hsame] at this
      rw [← this,History.finish,(hq s'.axis).2.2]
    rw [hsame,e1,e2] at hz
    cases k' : arr s' J q.start with
    | bot => rw [k'] at hz; exact absurd hz (by simp)
    | coe v' =>
      rw [k',← WithBot.coe_add,WithBot.coe_le_coe] at hz
      rw [← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe]
      linarith

/-- The two systems have the same normalized option scores above t. -/
theorem level_near (paths : UprightPaths.{u}) (h : Match s s' V L A H) (ht : -(5*L) ≤ t - β) (J : Bool) :
    Near t (level s β J) (level s' β J) (cont s) (cont s') := fun _ _ _ hs =>
  le_antisymm (max_le (level_le paths h ht hs) (le_max_right _ _))
    (max_le (level_le paths h.symm ht hs) (le_max_right _ _))

end TetrominoDeposition.Sh.Upright.Windows
