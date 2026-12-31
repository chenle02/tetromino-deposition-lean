/-
Le Chen. P:sh-chord, A1: the two ends of the interval of slopes. Book, Chapter 20. The rate
starts below a line of small slope and is above it at B, so there is a last crossing
(`Cell.Chord.last_below`), once for each side.
-/
module

public import TetrominoDeposition.Sh.SlopesWidth
public import TetrominoDeposition.Cell.ClosedRate
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Sh.Link.Slope

open Cell Cell.Chord

variable {v : ℝ → ℝ} {A B a b u w x y z ω c h s t e d p k r q X Y : ℝ} {f g : ℝ → ℝ} {D m : ℝ}

/-- The upper end of the search for a crossing. -/
def far (D z ω : ℝ) : ℝ := z + 4*D/ω + 1

lemma start_test (hf : ConvexOn ℝ univ f) (hl : ∀ u u' : ℝ, |f u - f u'| ≤ |u - u'|)
    (hz : 0 < z) (hω : 0 < ω) (h1 : ω < 1) (ht : f z ≤ f 0 + (1-ω)*z) :
    leftRate f (ω*z/16) ≤ 1 - 3*ω/4 := by
  have hp : 0 < ω*z := mul_pos hω hz
  have ha : ω*z/16 < z := by nlinarith
  have k := left_support hf (ω*z/16) z
  have q := (abs_le.1 (hl (ω*z/16) 0)).1
  rw [sub_zero,abs_of_pos (by linarith : 0 < ω*z/16)] at q
  by_contra! n
  have := mul_lt_mul_of_pos_left n (sub_pos.2 ha)
  nlinarith [mul_pos hω hp]

lemma final_rate (hf : ConvexOn ℝ univ f) (h0 : f 0 ≤ D) (hd : ∀ u : ℝ, |u| - D ≤ f u)
    (hx : 0 < x) (hB : 4*D < ω*x) : 1 - ω/2 < leftRate f x := by
  have k := left_support hf x 0
  have q := hd x
  rw [abs_of_pos hx] at q
  by_contra! n
  nlinarith [mul_le_mul_of_nonneg_right n hx.le]

/-- One side: a point where the rate is small and then grows quadratically. -/
lemma one_end (hf : ConvexOn ℝ univ f) (hl : ∀ u u' : ℝ, |f u - f u'| ≤ |u - u'|)
    (hD : 0 ≤ D) (h0 : f 0 ≤ D) (hd : ∀ u : ℝ, |u| - D ≤ f u)
    (hz : 0 < z) (hω : 0 < ω) (h1 : ω < 1) (ht : f z ≤ f 0 + (1-ω)*z) :
    ∃ a : ℝ, ω*z/16 ≤ a ∧ a ≤ far D z ω ∧ leftRate f a ≤ 1 - ω/2 ∧
      ∀ h ∈ Ioc (0:ℝ) 1, leftRate f a + ω/(4*(far D z ω + 1))*h^2 ≤ leftRate f (a+h) := by
  set B := far D z ω with hB
  have hp : 0 < ω*z := mul_pos hω hz
  have b0 : 0 < B := by rw [hB]; unfold far; positivity
  have bz : z < B := by
    rw [hB]; unfold far
    linarith [div_nonneg (mul_nonneg zero_le_four hD) hω.le]
  have bD : 4*D < ω*B := by
    have : ω*(4*D/ω) = 4*D := by field_simp
    rw [hB]; unfold far; nlinarith
  have hc : 0 < ω/(4*(B+1)) := by positivity
  let r := fun x : ℝ => 1 - 3*ω/4 + ω/(4*(B+1))*x
  have top {x : ℝ} (hx : x ≤ B+1) : r x ≤ 1 - ω/2 := by
    have k := mul_le_mul_of_nonneg_left hx hc.le
    rw [show ω/(4*(B+1))*(B+1) = ω/4 by field_simp] at k
    change 1 - 3*ω/4 + ω/(4*(B+1))*x ≤ _
    linarith
  obtain ⟨a,⟨ha,hb⟩,low,up⟩ := last_below hf (f := r) (B := B) (by fun_prop)
    (by nlinarith : ω*z/16 < B)
    ((start_test hf hl hz hω h1 ht).trans (le_add_of_nonneg_right (by positivity)))
    (fun x hx => (top hx.2).trans_lt (final_rate hf h0 hd (b0.trans_le hx.1)
      (bD.trans_le (mul_le_mul_of_nonneg_left hx.1 hω.le))))
  refine ⟨a,ha,hb.le,low.trans (top (by linarith)),fun h hh => ?_⟩
  refine le_trans ?_ (up h hh).le
  have q : h^2 ≤ h := by nlinarith [hh.1,hh.2]
  have k := mul_le_mul_of_nonneg_left q hc.le
  change _ ≤ 1 - 3*ω/4 + ω/(4*(B+1))*(a+h)
  change _ ≤ 1 - 3*ω/4 + ω/(4*(B+1))*a at low
  linarith

lemma rate_shift (f : ℝ → ℝ) (c x : ℝ) : leftRate (fun y => f (c+y)) x = leftRate f (c+x) := by
  unfold leftRate
  rw [derivWithin_comp_const_add]
  congr 1
  ext y
  rw [mem_vadd_set_iff_neg_vadd_mem,vadd_eq_add,mem_Iio,mem_Iio]
  constructor <;> intro k <;> linarith

/-- The two ends, centred. -/
theorem slopeMargin : SlopeMargin := by
  intro D z ω hD
  by_cases ok : 0 < z ∧ 0 < ω
  swap
  · exact ⟨0,1,one_pos,fun g _ _ _ _ _ h => (ok ⟨h.1,h.2.1⟩).elim⟩
  obtain ⟨hz,hω⟩ := ok
  have b0 : 0 < far D z ω := by unfold far; positivity
  refine ⟨far D z ω,ω/(4*(far D z ω + 1)),by positivity,fun g hg hl _ h0 hd hs => ?_⟩
  obtain ⟨_,_,h1,hm⟩ := hs
  obtain ⟨a,a1,a2,a3,a4⟩ := one_end hg hl hD h0 hd hz hω h1 ((le_max_left _ _).trans hm)
  obtain ⟨b,b1,b2,b3,b4⟩ := one_end (f := fun x => g (-x)) (mirror_convex hg)
    (fun u u' => (hl _ _).trans_eq (by rw [← abs_neg]; congr 1; ring)) hD (by simpa using h0)
    (fun u => by simpa using hd (-u)) hz hω h1 (by simpa using (le_max_right _ _).trans hm)
  have R (h : ℝ) : leftRate (centred g ((a-b)/2)) ((a+b)/2+h) = leftRate g (a+h) := by
    rw [show centred g ((a-b)/2) = fun y => g ((a-b)/2+y) from rfl,rate_shift]
    congr 1; ring
  have L (h : ℝ) : mirrorRate (centred g ((a-b)/2)) ((a+b)/2+h) =
      leftRate (fun x => g (-x)) (b+h) := by
    have e : (fun x => centred g ((a-b)/2) (-x)) =
        fun y => (fun x => g (-x)) (-((a-b)/2)+y) := by
      funext y; simp only [centred]; congr 1; ring
    rw [mirrorRate,e,rate_shift (fun x => g (-x)) (-((a-b)/2))]
    congr 1; ring
  have R0 := R 0
  have L0 := L 0
  simp only [add_zero] at R0 L0
  refine ⟨(a-b)/2,(a+b)/2,?_,by linarith,?_⟩
  · have : |(a-b)/2| ≤ (a+b)/2 - ω*z/16 := abs_le.2 ⟨by linarith,by linarith⟩
    linarith
  · exact ⟨by rwa [R0],by rwa [L0],fun h hh => by rw [R0,R]; exact a4 h hh,
      fun h hh => by rw [L0,L]; exact b4 h hh⟩

end TetrominoDeposition.Sh.Link.Slope
