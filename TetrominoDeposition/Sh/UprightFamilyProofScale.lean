/-
Le Chen. BAR3 normalized family. Scale a vacant or real score through a launch and the
subsequent shift. P:sh-bar-price, Chapter 20, and P:sh-bar-exchange.
-/
module

public import TetrominoDeposition.Sh.UprightFamilyTarget
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.Order.Hom.WithTopBot

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.FamilyProof

open Graphical Bar

variable (n : Counts) (r H : Time) (l : Ordered.Offers)

/-- From book units to cells. Only finite offers change. -/
def four : WithBot ℝ ≃o WithBot ℝ :=
  (OrderIso.mulLeft₀ (4 : ℝ) (by norm_num)).withBotCongr

lemma four_bot : four ⊥ = ⊥ := rfl
lemma four_coe (v : ℝ) : four ↑v = ↑(4*v) := rfl

lemma four_quarter (x : WithBot ℝ) : four (quarter x) = x := by
  cases x with
  | bot => rfl
  | coe v =>
    change ((↑(4 * (v/4)) : WithBot ℝ)) = ↑v
    rw [show 4 * (v / 4) = v by ring]

lemma four_add (x y : WithBot ℝ) : four (x + y) = four x + four y := by
  cases x with
  | bot => simp
  | coe v =>
    cases y with
    | bot => simp
    | coe w => rw [← WithBot.coe_add, four_coe, four_coe, four_coe, mul_add, WithBot.coe_add]

lemma four_max (x y : WithBot ℝ) : four (max x y) = max (four x) (four y) :=
  four.monotone.map_max

lemma four_unbot (x : WithBot ℝ) : (four x).unbotD 0 = 4 * x.unbotD 0 := by
  cases x with
  | bot => simp
  | coe v => rfl

lemma four_eq_bot (x : WithBot ℝ) : four x = ⊥ ↔ x = ⊥ := by
  exact (show four x = four ⊥ ↔ _ from four.injective.eq_iff)

lemma four_list {k : ℕ} (a : Fin k → ℝ) (f : Fin k → WithBot ℝ) :
    Finset.univ.sup (fun i => (↑(4 * a i) : WithBot ℝ) + f i) =
      four (Finset.univ.sup fun i => (↑(a i) : WithBot ℝ) + quarter (f i)) := by
  rw [map_finset_sup]
  simp only [Function.comp_def,four_add,four_coe,four_quarter]

local notation "A" => uprightOffers l
local notation "D" => cutData n r H l

lemma left (x : ℤ) : dA n edgeMarks r H A x = four ((D).left x) := by
  exact four_list l.offer (fun i => pval n edgeMarks r H x (l.site i))

lemma right (x : ℤ) : dJ n edgeMarks r H A x = four ((D).right x) :=
  (four_quarter _).symm

lemma continuation (x : ℤ) : hMax n edgeMarks r x = four ((D).cont x) :=
  (four_quarter _).symm

lemma first : mAVal n edgeMarks H A = 4 * (D).M := by
  have h : mABot n edgeMarks H A =
      four (Finset.univ.sup fun i : Fin l.size => (↑(l.offer i) : WithBot ℝ) +
        quarter (sMax n edgeMarks H (l.site i))) :=
    four_list l.offer (fun i => sMax n edgeMarks H (l.site i))
  rw [mAVal,h,four_unbot]
  rfl

lemma second : mJVal n edgeMarks H A = 4 * (D).J := by
  exact (congrArg (WithBot.unbotD (0 : ℝ))
    (four_quarter (sMax n edgeMarks H l.j)).symm).trans (four_unbot _)

lemma delta : deltaVal n edgeMarks H A = 4 * ((D).M - (D).J) := by
  rw [deltaVal,first n r H l,second n r H l,mul_sub]

lemma arrival (b : ℝ) (x : ℤ) : fArr n edgeMarks r H A (4*b) x = four ((D).arrival b x) := by
  rw [fArr, left n r H l, right n r H l, CutData.arrival, four_max, four_add, four_coe]

lemma labels (b : ℝ) : labAt n edgeMarks r H A (4*b) = (D).labelAt b := by
  funext x
  simp only [labAt, CutData.labelAt, arrival, left, right, four_eq_bot, ← four_coe, ← four_add,
    four.lt_iff_lt]

lemma launch (b : ℝ) (z x : ℤ) :
    launchArr stay move z (fArr n edgeMarks r H A (4*b)) x =
      four (launchArr 1 (3/4) z ((D).arrival b) x) := by
  have hs : stay = 4 * 1 := by norm_num [stay]
  have hm : move = 4 * (3/4) := by norm_num [move]
  unfold launchArr
  split_ifs <;> simp only [arrival, four_add, four_coe, four_max, hs, hm]

lemma launch_labels (b : ℝ) (z : ℤ) :
    launchLab move z (fArr n edgeMarks r H A (4*b)) (labAt n edgeMarks r H A (4*b)) =
      launchLab (3/4) z ((D).arrival b) ((D).labelAt b) := by
  have hm : move = 4 * (3/4) := by norm_num [move]
  funext x
  simp only [labels, launchLab, arrival, hm, ← four_coe, ← four_add,
    four.lt_iff_lt]

lemma shift {F G : ℤ → WithBot ℝ} (h : ∀ y, F y = four (G y))
    (lab : ℤ → Option Bool) (y : ℤ) :
    Exchange.PriceSample.shiftArr F lab y = four (Exchange.PriceSample.shiftArr G lab y) := by
  unfold Exchange.PriceSample.shiftArr
  split_ifs <;> simp only [four_max,four_bot,h]

lemma updated (b : ℝ) (z : ℤ) : gVal stay move n edgeMarks r H A (4*b) z =
    4 * (D).updated z b := by
  rw [gVal,CutData.updated]
  dsimp only
  rw [launch_labels,← four_unbot]
  apply congrArg (WithBot.unbotD 0)
  -- Use the order isomorphism on the indexed supremum, including its
  -- bottom convention. No choice of maximizing site enters this equality.
  refine Eq.trans ?_ (four.map_ciSup' _).symm
  apply congrArg sSup
  apply congrArg Set.range
  funext y
  rw [shift (launch n r H l b z), continuation n r H l, four_add]

end TetrominoDeposition.Sh.Upright.FamilyProof
