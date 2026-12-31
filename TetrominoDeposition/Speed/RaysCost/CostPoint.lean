/-
Le Chen. Interpolation of the two endpoint scores on an affine piece. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Interfaces
public import TetrominoDeposition.Ages.SlabScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Speed.RaysCost

open Graphical Cell Ages Rays

private lemma blend {l r u θ d a b Yl Yr L R : ℝ}
    (hl : l ≤ u+θ) (hr : u+θ ≤ r) (hs : l < r) (hd : 0 < d)
    (h₁ : (a+(l-u)*b)/d ≤ Yl+L) (h₂ : (a+(r-u)*b)/d ≤ Yr+R) :
    a+θ*b ≤ d*(|((r-(u+θ))/(r-l))*Yl + (((u+θ)-l)/(r-l))*Yr| + |L| + |R|) := by
  let w := (r-(u+θ))/(r-l)
  let z := ((u+θ)-l)/(r-l)
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs.le)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hs.le)
  have ws : w+z = 1 := by
    unfold w z
    rw [← add_div, div_eq_iff (sub_pos.mpr hs).ne']
    ring
  have bal : w*(l-u)+z*(r-u) = θ := by
    unfold w z
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff (sub_pos.mpr hs).ne']
    ring
  have wl : w*L ≤ |L| :=
    (mul_le_mul_of_nonneg_left (le_abs_self L) hw).trans
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [ws,hz]))
  have zr : z*R ≤ |R| :=
    (mul_le_mul_of_nonneg_left (le_abs_self R) hz).trans
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [ws,hw]))
  have eq : a+θ*b = w*(a+(l-u)*b)+z*(a+(r-u)*b) := by
    calc
      _ = (w+z)*a+(w*(l-u)+z*(r-u))*b := by rw [ws,bal,one_mul]
      _ = _ := by ring
  rw [mul_comm d, ← div_le_iff₀ hd]
  calc
    _ = w*((a+(l-u)*b)/d)+z*((a+(r-u)*b)/d) := by rw [eq]; ring
    _ ≤ w*(Yl+L)+z*(Yr+R) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ hw) (mul_le_mul_of_nonneg_left h₂ hz)
    _ ≤ |w*Yl+z*Yr| + |L| + |R| := by linarith only [wl,zr,le_abs_self (w*Yl+z*Yr)]

/-- The two signs control both directions of displacement on the same route. -/
lemma cost_point {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
    {l r u ν h T L R q : ℝ} {z : (Profile ℝ × Profile ℝ) × Ω} {x y : ℤ}
    (hp : Piece X l r u ν h) (hd : 0 < D X u T) (hs : X.HasScore 0 T u x y z.2 q)
    (hl : ∀ p, X.HasScore 0 T l x y z.2 p →
      (p - T*X.speed l)/D X u T ≤ Y X l u ν T (z.1.1,z.2) + L)
    (hr : ∀ p, X.HasScore 0 T r x y z.2 p →
      (p - T*X.speed r)/D X u T ≤ Y X r u ν T (z.1.2,z.2) + R) :
    q - T*X.speed u + h/4 * |(x : ℝ) - y - T*ν| ≤ D X u T *
      (|mix X l r u ν (h/4) T z| + |mix X l r u ν (-(h/4)) T z| + |L| + |R|) := by
  let a := q - T*X.speed u
  let b := (x : ℝ) - y - T*ν
  have hlt : l < r := by linarith only [hp.left,hp.right,hp.pos]
  have shift (e : ℝ) (he : e ∈ Icc l r) :
      q+(e-u)*((x : ℝ)-y)-T*X.speed e = a+(e-u)*b := by
    rw [hp.line e he]
    unfold a b
    ring
  have h₁ := hl _ (hs.tilt l)
  have h₂ := hr _ (hs.tilt r)
  rw [shift l ⟨le_rfl,hlt.le⟩] at h₁
  rw [shift r ⟨hlt.le,le_rfl⟩] at h₂
  have each (θ : ℝ) (he : |θ| = h/4) :
      a+θ*b ≤ D X u T * (|mix X l r u ν θ T z| + |L| + |R|) := by
    have ht := abs_le.mp he.le
    exact blend (θ := θ) (by linarith only [hp.left,hp.pos,ht.1])
      (by linarith only [hp.right,hp.pos,ht.2]) hlt hd h₁ h₂
  have hh : |h/4| = h/4 := abs_of_nonneg (by linarith only [hp.pos])
  change a+h/4*|b| ≤ _
  rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg hb]
    refine (each _ hh).trans (mul_le_mul_of_nonneg_left ?_ hd.le)
    exact add_le_add (add_le_add (le_add_of_nonneg_right (abs_nonneg _)) le_rfl) le_rfl
  · rw [abs_of_nonpos hb, mul_neg, ← neg_mul]
    refine (each (-(h/4)) ((abs_neg _).trans hh)).trans (mul_le_mul_of_nonneg_left ?_ hd.le)
    exact add_le_add (add_le_add (le_add_of_nonneg_left (abs_nonneg _)) le_rfl) le_rfl

end TetrominoDeposition.Speed.RaysCost
