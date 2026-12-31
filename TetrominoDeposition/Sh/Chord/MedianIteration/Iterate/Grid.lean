/-
Le Chen. P:sh-chord A4c. Grid lengths, caps and rounded widths. Book, Chapters 14 and 20.
Adapted from Cell/StripChoicesGrid, StripChoicesRatios, StripChoicesWidth and
StripChoicesPieces.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.ClosingTarget
public import TetrominoDeposition.Sh.Chord.MedianIteration.RampProof
public import TetrominoDeposition.Cell.CountCost
public import TetrominoDeposition.Cell.StripIterationLimit

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Marked.Iterate

open Graphical Cell
open Cell.Chord hiding Film frames flags tape childChanges

def count (H d : ℕ) := (2^H:ℕ)^(200+2000*d)
def arity (H : ℕ) := (2^H:ℕ)^2000
def length (H : ℕ) (T : Time) (d : ℕ) := T / (count H d : Time)
def period (H : ℕ) := (2^H:ℕ)^(2000*(100*H+2))

lemma grid (H d : ℕ) : count H (d+1) = count H d * arity H := by
  unfold count arity
  rw [← pow_add]
  exact congrArg (fun i : ℕ => (2^H:ℕ)^i)
    (by omega : 200 + 2000*(d+1) = 200 + 2000*d + 2000)

lemma count_pos (H d : ℕ) : 0 < count H d := by unfold count; positivity
lemma arity_pos (H : ℕ) : 0 < arity H := by unfold arity; positivity
lemma count_cast (H d : ℕ) : (count H d:ℝ) = (base H)^(200+2000*d) := by
  simp only [count,base,Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat]
lemma arity_cast (H : ℕ) : (arity H:ℝ) = (base H)^2000 := by
  simp only [arity,base,Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat]
lemma period_cast (H : ℕ) : (period H:ℝ) = periodRatio H := by
  have he : (2000:ℝ)*(divisions H+2) = ((2000*(100*H+2):ℕ):ℝ) := by
    unfold divisions
    push_cast
    rfl
  simp only [period,periodRatio,he,Real.rpow_natCast,base,Nat.cast_pow,Nat.cast_ofNat]

lemma grid_bounds {H d : ℕ} (hd : d ≤ 100*H) :
    (base H)^200 ≤ (count H d:ℝ) ∧ (count H d:ℝ) ≤ periodRatio H := by
  have h : 1 ≤ base H := Real.one_le_rpow (by norm_num) (Nat.cast_nonneg H)
  rw [count_cast,← period_cast]
  have he : (period H:ℝ) = (base H)^(2000*(100*H+2)) := by
    simp only [period,base,Nat.cast_pow,Nat.cast_ofNat,Real.rpow_natCast]
  rw [he]
  constructor <;> apply pow_le_pow_right₀ h <;> omega

lemma horizon (H d : ℕ) (T : Time) : (count H d:Time) * length H T d = T :=
  mul_div_cancel₀ _ (by exact_mod_cast (count_pos H d).ne')

lemma refine_length (H d : ℕ) (T : Time) :
    (arity H:Time) * length H T (d+1) = length H T d := by
  apply mul_left_cancel₀ (show (count H d:Time) ≠ 0 by exact_mod_cast (count_pos H d).ne')
  rw [← mul_assoc,← Nat.cast_mul,← grid,horizon,horizon]

lemma length_range {H d : ℕ} (hd : d ≤ 100*H) (T : Time) :
    (T:ℝ)/periodRatio H ≤ (length H T d:ℝ) ∧ length H T d ≤ T := by
  have hj := count_pos H d
  constructor
  · rw [length,NNReal.coe_div,NNReal.coe_natCast]
    exact div_le_div_of_nonneg_left T.coe_nonneg (by positivity) (grid_bounds hd).2
  · exact div_le_self (by exact zero_le) (by exact_mod_cast hj)

lemma factor {H : ℕ} (hH : 2040000 ≤ (H:ℝ)) :
    20 * (base H)^4 * momentOrder H < (base H)^100 := by
  let A := base H
  have h : 20 < A := by have hx : 40000000 ≤ A := (base_multiple hH).2.1; linarith
  have hA : 1 ≤ A := by linarith
  have hh : (H:ℝ) < A := by
    rw [show A = (2:ℝ)^H from Real.rpow_natCast _ _]
    exact_mod_cast (Nat.lt_two_pow_self (n:=H))
  have hq : momentOrder H ≤ A^10 := pow_le_pow_left₀ (Nat.cast_nonneg _) hh.le _
  calc
    _ ≤ 20*A^4*A^10 := mul_le_mul_of_nonneg_left hq (by change 0 ≤ 20*A^4; positivity)
    _ < A*A^4*A^10 := by gcongr
    _ = A^15 := by ring
    _ ≤ _ := pow_le_pow_right₀ hA (by decide)

lemma ratios {H d : ℕ} {T : Time} {R : ℝ} {S : Time → ℝ}
    (hs : RampScales T R S) (hd : d ≤ 100*H)
    (hr : (T:ℝ)/R ≤ (length H T d:ℝ)) :
    let Y := S (length H T d)
    0 < Y ∧ (count H d:ℝ)*Y^2 ≤ 4*(S T)^2 ∧ (base H)^100*Y ≤ 2*S T := by
  intro Y
  obtain ⟨hy,_,hy'⟩ := hs.piece _ hr (length_range hd T).2
  have ht : 0 < T := by exact_mod_cast hs.time
  have h : (count H d:ℝ)*Y^2 ≤ 4*(S T)^2 := by
    simpa only [mul_one,one_pow,one_mul] using
      calibrated_price ht (horizon H d T) zero_le_one zero_le_one hy.le hy' 1
  refine ⟨hy,h,le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) hs.main.le)⟩
  rw [mul_pow,← pow_mul,mul_pow,show (2:ℝ)^2 = 4 by norm_num]
  exact (mul_le_mul_of_nonneg_right (grid_bounds hd).1 (sq_nonneg _)).trans h

lemma compare {A q S Y z : ℝ} (ha : 1 ≤ A) (hq : 0 < q) (hy : 0 < Y)
    (hz : S/(10*A^2) ≤ z) (hf : 20*A^4*q < A^100) (hm : A^100*Y ≤ 2*S) :
    A^2*Y ≤ 2*S ∧ A^2*Y < z/q := by
  refine ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by decide : 2 ≤ 100))
    hy.le).trans hm,(lt_div_iff₀ hq).mpr (lt_of_lt_of_le ?_ hz)⟩
  apply (lt_div_iff₀ (by positivity : 0 < 10*A^2)).mpr
  have h := (mul_lt_mul_of_pos_right hf hy).trans_le hm
  linarith only [h]

lemma shifts_ok (H W : ℕ) :
    let L := (2^H:ℕ)^300
    (base H)^300 ≤ 2*(L:ℝ)+1 ∧
    ∀ x ∈ shifts L, |((x*(W:ℤ):ℤ):ℝ)| ≤ (base H)^300*(W:ℝ) := by
  intro L
  have hL : (L:ℝ) = (base H)^300 := by
    simp only [L,base,Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat]
  rw [← hL]
  refine ⟨by linarith [Nat.cast_nonneg (α:=ℝ) L],?_⟩
  intro x hx
  have h : |x| ≤ (L:ℤ) := abs_le.mpr (Finset.mem_Icc.mp hx)
  rw [Int.cast_mul,abs_mul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) W)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg W)

lemma interval {H d : ℕ} (hd : d ≤ 100*H) (T : Time) :
    (length H T d:ℝ) ∈ Icc ((T:ℝ)/periodRatio H) (2*T) := by
  have h := length_range hd T
  have he : (length H T d:ℝ) ≤ T := by exact_mod_cast h.2
  exact ⟨h.1,he.trans (by linarith [T.coe_nonneg])⟩

lemma next_ratio {H d : ℕ} {T : Time} {S : Time → ℝ} (hd : d < 100*H)
    (hy : RampScales T (periodRatio H) S) :
    (count H d:ℝ)*arity H*(S (length H T (d+1)))^2 ≤ 4*(S T)^2 := by
  rw [← Nat.cast_mul,← grid]
  exact (ratios hy (show d+1 ≤ 100*H from hd) (length_range hd T).1).2.1

/-- Rounding the child width to an integer gives room for the four-site
enlargement of a jump at either endpoint. -/
lemma allowance {W Y R : ℝ} (hr : 2 ≤ R) (hy : 0 < Y) (hw : W ≤ R*Y) :
    R^4*W + 4 < R^10*(⌈Y⌉₊:ℝ) := by
  have hr' : 0 < R := by linarith
  have hi : 1 ≤ (⌈Y⌉₊:ℝ) := by exact_mod_cast (show 1 ≤ ⌈Y⌉₊ from Nat.ceil_pos.mpr hy)
  have hc : R^5 + 4 < R^10 := by
    have hg : 32 ≤ R^5 := by
      have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hr 5
      norm_num at h
      exact h
    rw [show R^10 = (R^5)^2 by ring]
    nlinarith only [hg]
  calc
    _ ≤ R^4*(R*Y)+4 := by gcongr
    _ = R^5*Y+4 := by ring
    _ ≤ R^5*(⌈Y⌉₊:ℝ)+4*(⌈Y⌉₊:ℝ) := add_le_add
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))
      (le_mul_of_one_le_right (by norm_num) hi)
    _ = (R^5+4)*(⌈Y⌉₊:ℝ) := by ring
    _ < _ := mul_lt_mul_of_pos_right hc (zero_lt_one.trans_le hi)

lemma widths {H : ℕ} {K ζ a u T r t : ℝ} {v : ℝ → ℝ}
    (hv : ConvexOn ℝ univ v)
    (hH : 2040000 ≤ (H:ℝ)) (hk : 1 ≤ K) (hz : 0 < ζ) (hz' : ζ ≤ 1)
    (ht : RangeCutoff v a (periodRatio H) T)
    (hr : Relevant (powers H K ζ) v a u T r)
    (hl : t ∈ Icc (T/periodRatio H) (2*T)) :
    let R := periodRatio H
    let W := fun x => widthScale (powers H K ζ) v a u x r
    0 < W t ∧ 0 ≤ W T ∧ R^4*W T + 4 < R^10*(⌈W t⌉₊:ℝ) := by
  intro R W
  obtain ⟨ho,hR,_⟩ := parameterBounds H K ζ (by linarith) hk hz hz'
  have ht' := window_time ht.time hR ht.tiny hl
  have hw : 0 < W t := Slope.scale_width_pos ho hv hr.1 ht' hr.2.2.1
  have hw' : 0 < W T := Slope.scale_width_pos ho hv hr.1 ht.time hr.2.2.1
  have hm : W T ≤ R*W t :=
    (MarkRanges.range_ratios_of_convex hv ho hr.1 hr.2.2.1 ht.time
      (by linarith) ht' hl).2
  exact ⟨hw,hw'.le,allowance hR hw hm⟩

end TetrominoDeposition.Sh.Link.Marked.Iterate
