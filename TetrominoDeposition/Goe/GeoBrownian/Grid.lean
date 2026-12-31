/- Le Chen. Reachability, centering at the ray, and endpoint costs. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Test
public import TetrominoDeposition.Goe.GeoBrownian.Moment
public import TetrominoDeposition.Goe.GeoBrownian.Endpoint

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set
open scoped Topology
namespace TetrominoDeposition.Goe.Geo.Tilt

variable {h R : ℝ} {n L : ℕ} {φ : ℕ → ℕ}

lemma inside (hφ : StrictMono φ) (hd : IsDyadic h) (hh : 0 < h) (R : ℝ) :
    ∀ᶠ m in atTop, 6 * R * width (scale (φ m)) ≤ levels h (φ m) := by
  have ha : Tendsto (fun m => h * (scale (φ m):ℝ)^(1/3:ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      (tendsto_natCast_atTop_atTop.comp (scale_top hφ))).const_mul_atTop hh
  filter_upwards [hφ.tendsto_atTop.eventually (levels_exact hd),
    ha.eventually (eventually_ge_atTop (6*R*ell))] with m hm he
  rw [hm.1,width,← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right he (by positivity)) (le_of_eq ?_)
  rw [mul_assoc,← Real.rpow_add (by unfold scale; positivity),show (1/3:ℝ)+2/3=1 by norm_num,
    Real.rpow_one]

lemma coordinate (hn : 0 < n) {x : ℤ} (hx : |pos n x| ≤ R) :
    |(x:ℝ)| ≤ R * width n := by
  rwa [pos_eq,abs_div,abs_of_pos (width_pos hn), div_le_iff₀ (width_pos hn)] at hx

lemma window_all (hn : 0 < n) (hr : 3 * (ray L:ℝ) = L) (hR : 6 * R * width n ≤ L)
    (rev : Bool) {x k : ℤ} (hx : |pos n x| ≤ R) (hk : |pos n k| ≤ R) :
    k ∈ window L rev x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (coordinate hn hx)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (coordinate hn hk)
  unfold window
  split <;> rw [mem_Icc] <;> constructor <;> apply Int.cast_le (R := ℝ) |>.mp <;>
    push_cast <;> linarith

variable {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
  {w : T → Weights}

lemma errors_vanish (hw : FairWeights μ w) (hφ : StrictMono φ) (hd : IsDyadic h)
    (hh : 0 < h) (hh' : h ≤ 1) (rev : Bool) (x ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m => μ {t | ¬ Errors (scale (φ m)) (levels h (φ m)) rev (w t)
      (index (scale (φ m)) x) ε}) atTop (𝓝 0) := by
  let l := fun n : ℕ => ⌊h * n⌋₊
  have hl (n) : l n ≤ n := Nat.floor_le_of_le
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hh')
  have e := (Reverse.endpoints hw l (Eventually.of_forall hl) hε).comp (scale_top hφ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [inside hφ hd hh (|x|+1),
    ((sites x).comp (scale_top hφ)).abs.eventually_lt_const (lt_add_one |x|),
    regular hφ hd hh hh'] with m hR hx hm
  let n := scale (φ m)
  let i := index n x
  have hn : 0 < n := hm.1.trans hm.2.1
  have hi : |(i:ℝ)| ≤ n := by
    have h₁ : (levels h (φ m):ℝ) ≤ n := by exact_mod_cast hm.2.1
    have h₂ : 0 ≤ width n := (width_pos hn).le
    have h₃ : |(i:ℝ)| ≤ (|x| + 1) * width n := coordinate hn hx.le
    change 6 * (|x| + 1) * width n ≤ (levels h (φ m):ℝ) at hR
    linarith [abs_nonneg (i:ℝ)]
  have hi' : |i| ≤ (n:ℤ) := by exact_mod_cast hi
  refine measure_mono ?_
  intro t ht
  by_contra he
  apply ht
  intro k hk
  cases rev
  · simpa [bill,base] using hε.le
  simp only [bill,base,↓reduceIte,add_sub_cancel_left,abs_div]
  rw [
    abs_of_pos (height_pos (show 0 < scale (φ m) from hn)), div_le_iff₀ (height_pos (show 0 < scale (φ m) from hn))]
  apply le_of_not_gt
  intro hg
  simp only [window,↓reduceIte,mem_Icc] at hk
  refine he ⟨i,k+ray (levels h (φ m)),(abs_le.mp hi').1,(abs_le.mp hi').2,?_,?_,hg⟩
  · exact sub_le_iff_le_add.mp hk.1
  · exact le_sub_iff_add_le.mp hk.2

lemma aligned (hr : 3 * (ray L:ℝ) = L) (n : ℕ) (x : ℤ) :
    site n L (x + ray L) = pos n x := by
  unfold site pos
  simp only [site,Int.cast_zero,zero_div,sub_zero,Int.cast_natCast,Int.cast_add]
  congr 1; linarith

end TetrominoDeposition.Goe.Geo.Tilt
