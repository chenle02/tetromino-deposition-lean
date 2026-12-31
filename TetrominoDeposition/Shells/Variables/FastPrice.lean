/-
Le Chen. Extract a bound on the dual charge of a fast child. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Curvature

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

/-- The slack B(r), when present, is included in the second error unit. -/
def Efficient (D : Setup) (T A : ℝ) (p : History) :=
  p.cost D.v ≤ (1+D.ε)*PriceAt D p + 2*(A^3*D.S.B T)

def Paced (D : Setup) (T A : ℝ) (p : History) :=
  |displacement p| ≤ A^4*D.S.W T

def SlowEnough (D : Setup) (T A : ℝ) :=
  A^6*D.S.W T ≤ min D.q D.F.δ*T

lemma fast_algebra (D : Setup) {x y z e : ℝ} (hy : 0 ≤ y)
    (hx : x ≤ D.J*y) (h1 : x+y/2 ≤ z)
    (h2 : (1-D.ε)*z ≤ (1+D.ε)*x + 5*e) :
    y ≤ 20*e := by
  have he := mul_le_mul_of_nonneg_left hx D.tol.le
  have hε : D.ε ≤ 1/10 := by
    linarith only [D.small,D.tol,mul_le_mul_of_nonneg_right D.shrink D.tol.le]
  linarith only [he,h2,mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1-D.ε),
    mul_le_mul_of_nonneg_right hε hy, mul_le_mul_of_nonneg_right D.small hy,hy]

namespace Frame
variable (f : Frame D j X T A)
include f

lemma slow_speed {x : ℝ} (h : SlowEnough D T A) (hx : |x| ≤ A^6*D.S.W T) :
    |x| ≤ D.q*T ∧ |x/T| ≤ D.F.δ := by
  have h1 := hx.trans h
  rw [abs_div,abs_of_pos f.ht0,div_le_iff₀ f.ht0]
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) f.ht0.le),
    h1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) f.ht0.le)⟩

lemma fast_price (hp : p.Valid X o) (t : Fits p T (A^D.N*T))
    (bx : Framed D T A o p) (length : p.duration = T)
    (eff : Efficient D T A p) (pace : Paced D T A p) (small : SlowEnough D T A)
    (ha : p.On o a) (hb : p.On o b) (h : D.J * elapsed a b = T)
    (hw : D.B₀ * |displacement p / p.duration| ≤ |jump p a b / elapsed a b|) :
    D.F.Φ (elapsed a b) (jump p a b) ≤ 20*(A^3*D.S.B T) := by
  have hh : 0 < elapsed a b := pos_of_mul_pos_right (h.trans_gt f.ht0) D.J_pos.le
  have hab := (earlier (a:=a) (b:=b) (sub_pos.mp hh)).le
  have hv : |displacement p / p.duration| ≤ D.F.δ := by
    rw [length]
    exact (f.slow_speed small (le_trans pace (mul_le_mul_of_nonneg_right
      (f.A_power (by decide : 4 ≤ 6)) f.hW.le))).2
  refine fast_algebra D (D.shape.nonneg _ _ hh.le)
    (compare_speed D hh (h.trans length.symm) hw) (curvature D hp ha hb hh hv hw) ?_
  have hl := f.slice hp t bx (on_first hp) ha ha.2.1
  have hm := f.slice hp t bx ha hb hab
  have hr := f.slice hp t bx hb (on_last hp) hb.2.2
  unfold fare at hl hm hr
  unfold Efficient PriceAt at eff
  rw [cost_three f.cut hp ha hb hab] at eff
  linarith only [hl,hm,hr,eff]

end Frame

end TetrominoDeposition.Shells.Variables
