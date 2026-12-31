/-
Le Chen. Uniform improvement for every subinterval of the next length. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.SpeedCases

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

/-- A step is tied to the actual duration, without rounding the
number of steps in advance. -/
structure Step (D : Setup) (j : ℕ) (X : AxisZ) (o : ZeroOption)
    (T A : ℝ) (p : History) : Prop extends Frame D j X T A where
  small : SlowEnough D T A
  far : 2+40*D.F.C*D.J ≤ A
  valid : p.Valid X o
  fit : Fits p T (A^D.N*T)
  box : Framed D T A o p
  length : p.duration = T
  eff : Efficient D T A p
  pace : Paced D T A p

namespace Step
variable (f : Step D j X o T A p)
include f

lemma contract (ha : p.On o a) (hb : p.On o b)
    (h : D.J*elapsed a b = T) (hL : D.L ≤ elapsed a b) :
    |jump p a b| ≤ A^4/2 * D.S.W (elapsed a b) := by
  rcases le_total (D.B₀ * |displacement p / p.duration|) |jump p a b / elapsed a b| with hw|hw
  · exact fast_case D hL h f.hA1 f.far
      (f.fast_price f.valid f.fit f.box f.length f.eff f.pace f.small ha hb h hw)
  · rw [f.length] at hw
    exact slow_case D hL h f.pace hw

lemma paced_sub (ha : p.On o a) (hb : p.On o b)
    (h : D.J*elapsed a b = T) (hL : D.L ≤ elapsed a b) (hB : A^4 ≤ 2*B^4) :
    Paced D (elapsed a b) B (p.restrict a b) := by
  have hab := (earlier (a:=a) (b:=b) (sub_pos.mp (zero_lt_one.trans_le (D.unit.trans hL)))).le
  have he : (p.restrict a b).finish = p.site b := cut_site f.cut f.valid ha hb
    ⟨hab,le_rfl⟩
  rw [Paced,displacement,he]
  exact (f.contract ha hb h hL).trans (mul_le_mul_of_nonneg_right
    (by linarith : A^4/2 ≤ B^4) (D.phys.W_pos (zero_lt_one.trans_le (D.unit.trans hL))).le)

end Step

end TetrominoDeposition.Shells.Variables
