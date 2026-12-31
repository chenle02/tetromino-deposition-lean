/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Retain both layers of the
cuts when interpolating the position. Adapted from Cell.PhysicalConfinement modules Mesh,
Interpolate and Deterministic.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofControl

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Strip

open Cell Endgame Function Cell.PhysicalConfinement Cell.PhysicalScaleRatio Cell.PhysicalExcess
open scoped ENNReal

section

variable {n : Counts} {w s t : Time} {x y q : ℤ} {cs : List ℤ} {m : ℕ}
/-- At each grid time retain the site and reward of the later leg.
Each pair of consecutive legs determines a piece of the original route. -/
lemma route_mesh (ht : (t : ℝ) = m * (s : ℝ))
    (h : Route n Upright.M w y (Ioc w (w+t)) cs x q) :
    ∃ p d : ℕ → ℤ, p 0 = x ∧ p m = y ∧ d 0 = q ∧ d m = 0 ∧
      (∀ j ≤ m, modOrdCut n Upright.M w (w+t) cs x y q (gridTime w s j) (p j)) ∧
      ∀ j < m, d j - d (j+1) ∈ weightsAt n Upright.M
        (gridTime w s j) (gridTime w s j + s) (p j) (p (j+1)) := by
  have split (j : ℕ) (hj : j ≤ m) :=
    cut_route (grid_between w ht hj).1 (grid_between w ht hj).2 h
  choose! p l e f d hl he hc hq using split
  have h0 := Modulus.prefix_agree (hl 0 (Nat.zero_le _)) h
    (e := e 0) (f := []) (by simpa using (hc 0 (Nat.zero_le _)).symm)
  have hm := hl m le_rfl
  rw [grid_end w ht] at hm
  have hz : Route n Upright.M (w+t) y (Ioc (w+t) (w+t)) [] y 0 :=
    .stop fun _ hu => (not_lt_of_ge hu.2 hu.1).elim
  have hend := Modulus.prefix_agree hm hz (e := e m) (f := cs) (by simpa using (hc m le_rfl).symm)
  refine ⟨p,d,h0.1,hend.1,h0.2,hend.2,?_,?_⟩
  · exact fun j hj => ⟨l j,e j,d j,f j,hl j hj,he j hj,hc j hj,hq j hj⟩
  intro j hj
  obtain ⟨z,l',e',u,v,hu,hv,hl',hd⟩ :=
    cut_route (gridTime_le s.coe_nonneg (Nat.le_succ j))
      (grid_between w ht hj).2 (hl j hj.le)
  obtain ⟨hz',hv'⟩ := Modulus.prefix_agree hu (hl (j+1) hj)
    (e := e' ++ e j) (f := e (j+1)) (by rw [← List.append_assoc,← hl',← hc j hj.le,hc (j+1) hj])
  rw [hd,hv',add_sub_cancel_right,← hz']
  exact ⟨e',hv⟩

end

section

variable {n : Counts} {w s t : Time} {z v b γ c A L ζ : ℝ}
  {x y q : ℤ} {cs : List ℤ} {m : ℕ}
/-- Ordinary positions at the right endpoints of the pieces are enough.
The other cut is arbitrary, including the opposite face of this endpoint. -/
lemma interpolate (hm : 1 ≤ m) (hs : 1 ≤ (s:ℝ)) (ht : (t:ℝ) = m * (s:ℝ))
    (hb : 0 < b) (hg : 0 < γ) (hc : 0 < c) (hL : 0 < L) (hA : 0 < A)
    (hz : 1 / (m:ℝ) ≤ ζ) (hsmall : ((A + L)/c)*(2 / (m:ℝ)) ^ γ ≤ ζ)
    (h : Control n w t z v b γ c A)
    (hr : Route n Upright.M w y (Ioc w (w+t)) cs x q) (hy : |(y:ℝ)-z| ≤ b^2)
    (hu : -L ≤ ((q:ℝ)-(t:ℝ)*v)/b)
    {p : ℕ → ℤ}
    (hp : ∀ j ≤ m, modOrdCut n Upright.M w (w+t) cs x y q (gridTime w s j) (p j))
    (he : ∀ j ≤ m, |(p j:ℝ) - z - ((m:ℝ)-j)*(b^2/m)| ≤ 2*ζ*b^2) :
    inPhysicalStrip n Upright.M w t z b ζ cs x y q := by
  intro r e u hrt hpos
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  obtain ⟨i,hi,hl,hr'⟩ := grid_interval (s := s) (r := r) (w := w) hm
    (by rwa [grid_end w ht])
  have ha : modBackAge w t (gridTime w s (i+1)) ≤ modBackAge w t r := by
    exact sub_le_sub_left (by exact_mod_cast hr') _
  have hd : modBackAge w t r ≤ modBackAge w t (gridTime w s (i+1)) + s := by
    have hi' : (gridTime w s i:ℝ) ≤ r := by exact_mod_cast hl
    unfold modBackAge
    rw [gridTime_succ]
    push_cast
    linarith
  have hmot := (h x y q cs hr hy).2 _ _ false e _ _ (grid_between w ht hi) hrt ha
    (hp (i+1) hi) hpos
  obtain ⟨h₁,h₂⟩ := time_fraction hm' hs ht ha hd
  have h₃ := motion hc hg hb hL hA hu h₁ h₂ hsmall hmot
  rw [grid_age ht] at ha hd
  have h₄ := line_shift (b := b) hm' (zero_lt_one.trans_le hs) ht hz ha hd
  obtain ⟨h₅,h₆⟩ := abs_le.mp (he (i+1) hi)
  obtain ⟨h₇,h₈⟩ := abs_le.mp h₃
  obtain ⟨h₉,h₁₀⟩ := abs_le.mp h₄
  apply abs_le.mpr
  constructor <;> linarith only [h₅,h₆,h₇,h₈,h₉,h₁₀]

end

section

variable {n : Counts} {w s t : Time} {m : ℕ}
    {z v b u L D ζ γ c A A' e : ℝ}

def Confined (n : Counts) (w t : Time) (z v b ζ L e : ℝ) : Prop :=
  ∀ (x y q : ℤ) (cs : List ℤ),
    Route n Upright.M w y (Ioc w (w+t)) cs x q →
    |(y:ℝ)-z| ≤ ζ*b^2 →
    -L ≤ ((q:ℝ)-(t:ℝ)*v)/b →
    1-ζ/4 ≤ ((x:ℝ)-y)/b^2 →
    inPhysicalStrip n Upright.M w t z b ζ cs x y q ∧ ((x:ℝ)-y)/b^2 ≤ 1+e

lemma deterministic (hm : 1 ≤ m) (hs : 1 ≤ (s:ℝ)) (ht : (t:ℝ) = m * (s:ℝ))
    (hb : 0 < b) (hu : 0 < u) (hg : 0 < γ) (hc : 0 < c)
    (hL : 0 < L) (hA : 0 < A) (hA' : 0 < A') (hd : D = 1+(A+L)/c)
    (hζ : 0 < ζ) (hζ' : ζ < 1/8)
    (hz : 1 / (m:ℝ) ≤ ζ) (hsmall : ((A+L)/c)*(2 / (m:ℝ)) ^ γ ≤ ζ)
    (hlo : 1 / (m:ℝ) ≤ u^2 / b^2) (hhi : u^2 / b^2 ≤ (1+ζ/16)/(m:ℝ))
    (h : Control n w t z v b γ c A)
    (htest : Speed n w t z v b (m*(L+A')) (m*D) (min e (ζ/8)))
    (hupper : ∀ j < m, Upper n (gridTime w s j) s z v u (m*D) A')
    (htests : ∀ j < m, Speed n (gridTime w s j) s z v u (m*(L+A')) (m*D) (min e (ζ/8))) :
    Confined n w t z v b ζ L e := by
  intro x y q cs hr hy hq hxy
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hD : 1 ≤ D := by rw [hd]; exact le_add_of_nonneg_right (by positivity)
  have hD' := zero_lt_one.trans_le hD
  have hy' := hy.trans (mul_le_of_le_one_left (sq_nonneg _) (show ζ ≤ 1 by linarith))
  refine ⟨?_,?_⟩
  · obtain ⟨hw,hbu,hw'⟩ := Cell.PhysicalConfinement.width_bounds hm hb hu hζ hζ' hlo hhi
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

end

end Strip

end TetrominoDeposition.Sh.Upright.Ratios
