/-
Le Chen. Combine the piece tests on the original route. Book, Chapter 16 (E:tt-strip).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.Widths
public import TetrominoDeposition.Cell.PhysicalConfinement.PieceTest
public import TetrominoDeposition.Cell.PhysicalConfinement.Interpolate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical PhysicalScaleRatio

variable {n : Counts} {a : Bits} {w s t : Time} {m : ℕ}
    {z v b u L D ζ γ c A A' e : ℝ}

def Confined (n : Counts) (a : Bits) (w t : Time) (z v b ζ L e : ℝ) : Prop :=
  ∀ (x y q : ℤ) (cs : List ℤ),
    Route n (marks a) w y (Ioc w (w+t)) cs x q →
    |(y:ℝ)-z| ≤ ζ*b^2 →
    -L ≤ ((q:ℝ)-(t:ℝ)*v)/b →
    1-ζ/4 ≤ ((x:ℝ)-y)/b^2 →
    inPhysicalStrip n (marks a) w t z b ζ cs x y q ∧ ((x:ℝ)-y)/b^2 ≤ 1+e

lemma deterministic (hm : 1 ≤ m) (hs : 1 ≤ (s:ℝ)) (ht : (t:ℝ) = m * (s:ℝ))
    (hb : 0 < b) (hu : 0 < u) (hg : 0 < γ) (hc : 0 < c)
    (hL : 0 < L) (hA : 0 < A) (hA' : 0 < A') (hd : D = 1+(A+L)/c)
    (hζ : 0 < ζ) (hζ' : ζ < 1/8)
    (hz : 1 / (m:ℝ) ≤ ζ) (hsmall : ((A+L)/c)*(2 / (m:ℝ)) ^ γ ≤ ζ)
    (hlo : 1 / (m:ℝ) ≤ u^2 / b^2) (hhi : u^2 / b^2 ≤ (1+ζ/16)/(m:ℝ))
    (h : Control n a w t z v b γ c A)
    (htest : Speed n a w t z v b (m*(L+A')) (m*D) (min e (ζ/8)))
    (hupper : ∀ j < m, Upper n a (gridTime w s j) s z v u (m*D) A')
    (htests : ∀ j < m, Speed n a (gridTime w s j) s z v u (m*(L+A')) (m*D) (min e (ζ/8))) :
    Confined n a w t z v b ζ L e := by
  intro x y q cs hr hy hq hxy
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hD : 1 ≤ D := by rw [hd]; exact le_add_of_nonneg_right (by positivity)
  have hD' := zero_lt_one.trans_le hD
  have hy' := hy.trans (mul_le_of_le_one_left (sq_nonneg _) (show ζ ≤ 1 by linarith))
  refine ⟨?_,?_⟩
  · obtain ⟨hw,hbu,hw'⟩ := width_bounds hm hb hu hζ hζ' hlo hhi
    obtain ⟨p,d,hp₀,hpm,hd₀,hdm,hp,hstep⟩ := route_mesh ht hr
    have hnear (j : ℕ) (hj : j < m) : |(p (j+1):ℝ)-z| ≤ ((m:ℝ)*D)*u^2 :=
      mesh_range hc hb hD' hd hw hy' hq ((h x y q cs hr hy').1 _ false _
        (grid_between w ht hj) (hp _ hj))
    have hup (j : ℕ) (hj : j < m) :=
      hupper j hj _ _ _ (hstep j hj) (hnear j hj)
    have htotal := (le_div_iff₀ hb).mp hq
    rw [← hd₀] at htotal
    have hlow {i : ℕ} (hi : i < m) := piece_lower hL hA' hu hbu ht hdm htotal (by
      intro j hj
      simpa only [Int.cast_sub] using hup j hj) hi
    have hdist (j : ℕ) (hj : j < m) :
        (p j:ℝ) - p (j+1) ≤ (1+ζ/4)*(b^2/m) := by
      have hdj := htests j hj _ _ _ (hstep j hj) (hnear j hj)
        (by simpa only [Int.cast_sub] using hlow hj)
      refine le_trans ?_ hw'
      apply (div_le_iff₀ (by positivity : 0 < u^2)).mp
      exact hdj.trans (by linarith only [min_le_right e (ζ/8)])
    apply interpolate hm hs ht hb hg hc hL hA hz hsmall h hr hy' hq hp
    exact fun _ hi => grid_error (p := p) (z := z) hm hζ (by positivity : 0 < b^2) (by rwa [hpm])
      (by rw [hp₀,hpm]; exact (le_div_iff₀ (by positivity)).mp hxy) hdist hi
  · have hw : (1:ℝ) ≤ m * D := one_le_mul_of_one_le_of_one_le hm' hD
    have hl : L ≤ (m:ℝ)*(L+A') := by nlinarith
    have hd' := htest x y q ⟨cs,hr⟩
      (hy'.trans (le_mul_of_one_le_left (sq_nonneg _) hw)) ((neg_le_neg hl).trans hq)
    exact hd'.trans (by linarith only [min_le_left e (ζ/8)])

end TetrominoDeposition.Cell.PhysicalConfinement
