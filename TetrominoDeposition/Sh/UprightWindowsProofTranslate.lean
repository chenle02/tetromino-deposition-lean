/-
Le Chen. T:sh-order, I12e. Translation of the missing site, reward and price floor for
either launch. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofRaw

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Exchange.Windows (entry)

variable {s : System} {b L u w : ℝ}

lemma vacancy_translate (d : Bool)
    (vu : (data s).u s.cut.2 b = u + best s true)
    (vw : (data s).w s.cut.2 b = w + best s true) :
    (data s).vacancy s.cut.2 b d =
      (site d u w + s.cut.2, min (u + leftBonus d) (w + rightBonus d) + best s true) := by
  have gt0 : (u + best s true + 3/4 > w + best s true) ↔ u + 3/4 > w := by
    constructor <;> intro <;> linarith
  have gt1 : (w + best s true + 3/4 > u + best s true) ↔ w + 3/4 > u := by
    constructor <;> intro <;> linarith
  cases d <;> simp only [CutData.vacancy,vu,vw,site,leftBonus,rightBonus,ite_true,
    Bool.false_eq_true,ite_false,gt0,gt1,add_zero,← min_add_add_right] <;>
    congr 1
  · split_ifs <;> omega
  · rw [add_right_comm u]
  · split_ifs <;> omega
  · rw [add_right_comm w]

lemma floor_translate (s : System) (b L : ℝ) :
    max (data s).M ((data s).J + b) - L = (max 0 (b - tie s) - L) + best s true := by
  have e : max (data s).M ((data s).J + b) =
      max (0 + best s true) ((b - tie s) + best s true) := by
    congr 1
    · rw [zero_add]; rfl
    · change best s false + b = _
      unfold tie; ring
  rw [e,max_add_add_right]; ring

lemma gain_translate (hs : Admissible s) (h0 : level s 0 true 0 ≠ ⊥)
    (vu : (data s).u s.cut.2 b = u + best s true)
    (vw : (data s).w s.cut.2 b = w + best s true) (d : Bool) :
    (data s).gain s.cut.2 b d (some L) =
      min L (max (min (u + leftBonus d) (w + rightBonus d) + cont s (site d u w)
        - max (gain (if d then 1 else 0) (level s 0 true) (level s (b - tie s) false) (cont s))
          (max 0 (b - tie s) - L)) 0) := by
  have hb : (if d then s.cut.2+1 else s.cut.2) = (if d then 1 else 0) + s.cut.2 := by
    cases d <;> simp
    omega
  simp only [CutData.gain,vacancy_translate d vu vw,hb,raw_gain hs h0,floor_translate]
  rw [max_add_add_right]
  unfold cont
  congr 2
  ring

end TetrominoDeposition.Sh.Upright.Windows
