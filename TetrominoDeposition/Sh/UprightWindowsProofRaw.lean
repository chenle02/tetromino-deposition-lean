/-
Le Chen. T:sh-order, I12e. The mixed arrival, labels and launch maximum in cut
coordinates. Adapted from Exchange.WindowsCapped. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofShift

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Function
open Bar (launchArr launchLab)
open Exchange.PriceSample (shiftArr)
open Exchange.Windows (entry label add_lt_iff sup_const)

variable {s : System} {b : ℝ} {i l : ℤ}

/-- The price at which the two class maxima tie. -/
def tie (s : System) : ℝ := best s true - best s false

variable (s) (b)

/-- The two arrivals and the mixed arrival in the integrand. -/
def raw (y : ℤ) : WithBot ℝ :=
  (data s).arrival b y

lemma level_true : level s 0 true i + ((best s true:ℝ):WithBot ℝ) =
    (data s).left (i+s.cut.2) := by
  unfold level
  rw [add_assoc,← WithBot.coe_add]
  simp
  rfl

lemma level_false : level s (b - tie s) false i + ((best s true:ℝ):WithBot ℝ) =
    (data s).right (i+s.cut.2) + (b:WithBot ℝ) := by
  unfold level tie
  rw [add_assoc,← WithBot.coe_add]
  rw [show b - (best s true - best s false) - best s false + best s true = b by ring]
  rfl

lemma raw_entry : raw s b (i+s.cut.2) =
    entry (level s 0 true) (level s (b - tie s) false) i + ((best s true:ℝ):WithBot ℝ) := by
  rw [entry,← max_add_add_right,level_true,level_false]
  rfl

lemma raw_label : (data s).labelAt b (i+s.cut.2) =
    label (level s 0 true) (level s (b - tie s) false) i := by
  have h1 : raw s b (i+s.cut.2) = ⊥ ↔
      max (level s 0 true i) (level s (b - tie s) false i) = ⊥ := by
    rw [raw_entry,WithBot.add_eq_bot]
    simp [entry]
  have h2 : (data s).left (i+s.cut.2) <
      (data s).right (i+s.cut.2) + (b:WithBot ℝ) ↔
      level s 0 true i < level s (b - tie s) false i := by
    rw [← level_true,← level_false,add_lt_iff]
  unfold CutData.labelAt label
  change (if raw s b (i+s.cut.2) = ⊥ then _ else _) = _
  simp only [h1,h2]

variable {s} {b}

lemma raw_gain (hs : Admissible s) (h0 : level s 0 true 0 ≠ ⊥) :
    (data s).updated (l+s.cut.2) b =
      gain l (level s 0 true) (level s (b - tie s) false) (cont s) + best s true := by
  set a := level s 0 true
  set j := level s (b - tie s) false
  have hfin : (range fun y => updated l a j y + (cont s y:WithBot ℝ)).Finite :=
    updated_finite (level_finite hs _ _) (level_finite hs _ _)
  have e : (range fun y : ℤ => shiftArr
      (launchArr 1 (3/4) (l+s.cut.2) ((data s).arrival b))
      (launchLab (3/4) (l+s.cut.2) ((data s).arrival b)
        ((data s).labelAt b)) y +
      (data s).cont y) =
      range fun y => (updated l a j y + (cont s y:WithBot ℝ)) + ((best s true:ℝ):WithBot ℝ) := by
    rw [← (Equiv.addRight s.cut.2).surjective.range_comp]
    congr 1
    funext y
    simp only [comp_apply,Equiv.coe_addRight]
    rw [updated_shift]
    have e1 : (fun i => (data s).arrival b (i+s.cut.2)) =
        fun i => entry a j i + ((best s true:ℝ):WithBot ℝ) := funext fun i => raw_entry s b
    have e2 : (fun i => (data s).labelAt b (i+s.cut.2)) =
        label a j := funext fun i => raw_label s b
    have e3 : (data s).cont (y+s.cut.2) = (cont s y:WithBot ℝ) := by
      exact cont_eq hs y
    rw [e1,e2,e3,updated_const,add_right_comm]
    rfl
  obtain ⟨y,hy⟩ := updated_present (l := l) (j := j) h0
  have hne : sSup (range fun y => updated l a j y + (cont s y:WithBot ℝ)) ≠ ⊥ :=
    ne_bot_of_gt ((bot_lt_iff_ne_bot.mpr
      (WithBot.add_ne_bot.mpr ⟨hy,WithBot.coe_ne_bot (a := cont s y)⟩)).trans_le
        (le_csSup hfin.bddAbove ⟨y,rfl⟩))
  simp only [CutData.updated,gain]
  rw [e,sup_const hfin]
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp hne
  rw [← hv]
  rfl

/-- The truncated integrand on its set of prices, in normalized arrays. -/
def priced (s : System) (L β : ℝ) : ℝ :=
  if |β| ≤ L then core L β (level s 0 true) (level s β false) (cont s) else 0

end TetrominoDeposition.Sh.Upright.Windows
