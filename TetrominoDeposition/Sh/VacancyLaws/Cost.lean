/- Le Chen. X1b. Bounding the absolute cost before taking expectations. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.Safe

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

namespace Bound
variable {D : Rows} {F H : Scores} {K r c b : ℝ} {i : ℤ}

lemma cost (hd : BoundedRows D) (ha : safe D.A K K) (hb : safe D.B K K)
    (hh : ∀ i v, D.H i = ↑(v : ℝ) → |v| ≤ K * (1 + |(i:ℝ)|)) (hk : 1 ≤ K)
    (b : ℝ) : absoluteCost D b ≤ 200*K^4*(1+|b|) := by
  have kn : 0 ≤ K := zero_le_one.trans hk
  have ks := one_le_pow₀ hk (n := 2)
  have kl := mul_nonneg kn (sub_nonneg.mpr hk)
  let W := 6*K^2+|b|
  have hw : 0 ≤ W := by unfold W; positivity
  have hs := safe_hat ha hb b
  have baseW : |base D b| ≤ W := (hs.score (hd.shift b) hh hk (hd.base_eq b)).trans
    (by unfold W; nlinarith)
  let J := Finset.Icc (-⌊K+1⌋) ⌊K+1⌋
  have mem (i : ℤ) (hi : |(i:ℝ)| ≤ K+1) : i ∈ J := by
    rw [abs_le] at hi
    rw [Finset.mem_Icc,neg_le]
    exact ⟨Int.le_floor.mpr (by push_cast; linarith),Int.le_floor.mpr hi.2⟩
  have card : (J.card:ℝ) ≤ 2*(K+1)+1 := by
    have hf : 0 ≤ ⌊K+1⌋ := Int.floor_nonneg.mpr (by positivity)
    unfold J
    rw [Int.card_Icc,← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [Int.floor_le (K+1)]
  have bound (f : ℤ → ℝ) (hq : ∀ i ∉ J, f i = base D b)
      (h : ∀ i, |f i| ≤ W) :
      (∑' i, |f i - base D b|) ≤ (2*(K+1)+1)*(2*W) := by
    rw [tsum_eq_sum (s := J) (fun i hi => by simp [hq i hi])]
    calc
      _ ≤ ∑ _i ∈ J, 2*W := Finset.sum_le_sum fun i _ =>
        (abs_sub _ _).trans (by linarith [h i])
      _ ≤ _ := by rw [Finset.sum_const,nsmul_eq_mul]; gcongr
  have hl := bound (last D b) (fun i hi => last_quiet
    (fun h => hi (mem i (hs.site h))) hd) (fun i =>
      ((hs.launch i).score (finite_launch (hd.shift b) i) hh hk
        ((swap hd b i).symm.trans (last_eq hd b i))).trans (by unfold W; nlinarith))
  have hf := bound (first D b) (fun i hi => first_quiet (fun h => by
    apply hi
    apply mem
    rcases present.mp h with h|h
    · linarith [ha.site h]
    linarith [hb.site h])) (fun i =>
      ((safe_hat (D := update D i) (ha.launch i) (hb.launch i) b).score
        ((hd.up i).shift b) hh hk ((hd.up i).base_eq b)).trans (by unfold W; nlinarith))
  calc
    _ ≤ (1+4*(2*(K+1)+1))*W := by unfold absoluteCost; linarith only [hl,hf,baseW]
    _ ≤ 21*K^2*(7*K^2*(1+|b|)) := by
      apply mul_le_mul _ _ hw (by positivity)
      · nlinarith
      unfold W
      nlinarith [mul_nonneg (sub_nonneg.mpr ks) (abs_nonneg b),abs_nonneg b]
    _ ≤ _ := by nlinarith [show 0 ≤ K^4*(1+|b|) by positivity]

end Bound

end TetrominoDeposition.Sh.Vacancy
