/-
Le Chen. All places of the launch in the slab: the proof of SlabPlaces. The places between
1/512 and 1/256 of the slab have at least the share 1/(1536 L³) each.
-/
module

public import TetrominoDeposition.Mix.PlaceShare
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

open Finset

namespace TetrominoDeposition.Mix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w K a : ℕ} {o z : ι}

lemma le_of_squares {x y : ℝ} (h : x^2 ≤ y^2) (hy : 0 ≤ y) : x ≤ y :=
  (le_abs_self x).trans (abs_le_of_sq_le_sq h hy)

/-- The share for a place between 1/512 and 1/256 of the slab. -/
lemma early_share (h : z ≠ o) {l : ℝ} (hl : l = Real.log (8*Fintype.card ι))
    (hK : 2^21*l ≤ K) (hw : 2^21*((w:ℝ)^2*l) ≤ K)
    (ha : (Fintype.card ι:ℝ)*K/512 ≤ a) (ha' : (a:ℝ) ≤ Fintype.card ι*K/256) :
    (Fintype.card ι:ℝ)^(Fintype.card ι*K-1) ≤ 1536*(Fintype.card ι:ℝ)^3*
      ((placeWords (Fintype.card ι*K-1) a w K o z).card : ℝ) := by
  have hL : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card_iff.2 ⟨z,o,h⟩
  have hl1 : 1 ≤ l := by
    rw [hl,Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_three]
  have hk : (2:ℝ)^21 ≤ K := by nlinarith
  have hk0 : (0:ℝ) < K := by linarith [show (0:ℝ) < 2^21 by norm_num]
  have hw0 : (0:ℝ) ≤ w := Nat.cast_nonneg _
  have hp : 2*(K:ℝ) ≤ Fintype.card ι*K := mul_le_mul_of_nonneg_right hL hk0.le
  let S := √(4*K*l)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS : S^2 = 4*K*l := Real.sq_sqrt (by positivity)
  have hkl : (K:ℝ) ≤ K*l := le_mul_of_one_le_right hk0.le hl1
  have hKK : 2^21*(K*l) ≤ (K:ℝ)*K := by nlinarith
  have hSk : S ≤ K/512 := le_of_squares (by rw [hS]; nlinarith) (by positivity)
  have hw2 : (w:ℝ)^2 ≤ K/2^21 := by
    have : (w:ℝ)^2 ≤ (w:ℝ)^2*l := le_mul_of_one_le_right (by positivity) hl1
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hwS : (w:ℝ) ≤ S/2048 := le_of_squares (by
    rw [div_pow,hS]
    linarith) (by positivity)
  have h1S : (1:ℝ) ≤ S/2048 := le_of_squares (by
    rw [div_pow,hS]
    linarith) (by positivity)
  have hwm : (w:ℝ)*S ≤ K/512 := le_of_squares (by
    rw [mul_pow,hS]
    have := mul_le_mul_of_nonneg_right hw hk0.le
    linarith) (by positivity)
  let W := ⌈2*(S/16)+w⌉₊
  have hW : 2*(S/16)+w ≤ (W:ℝ) := Nat.le_ceil _
  have hW' : (W:ℝ) ≤ 3*S/16 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2*(S/16)+(w:ℝ) by positivity)
    change (W:ℝ) < _ at this
    linarith
  have hW0 : (0:ℝ) ≤ W := Nat.cast_nonneg _
  have hwa : w ≤ a := by
    have : (w:ℝ) ≤ a := by linarith
    exact_mod_cast this
  obtain ⟨n₁,rfl⟩ : ∃ n₁, a = n₁+w := ⟨a-w,by omega⟩
  have hfit : n₁+w+W+1 ≤ Fintype.card ι*K := by
    have : (((n₁+w:ℕ):ℝ)+W+1) ≤ Fintype.card ι*K := by linarith
    exact_mod_cast this
  obtain ⟨n₂,hn⟩ : ∃ n₂, n₁+w+(n₂+W)+1 = Fintype.card ι*K :=
    ⟨Fintype.card ι*K-(n₁+w+W+1),by omega⟩
  have hnr : (n₁:ℝ)+w+(n₂+W)+1 = Fintype.card ι*K := by exact_mod_cast hn
  push_cast at ha ha'
  have hc0 : (0:ℝ) < Fintype.card ι := by linarith
  have m₁ : (K:ℝ)/1024 ≤ n₁/Fintype.card ι := by
    rw [le_div_iff₀ hc0]
    linarith
  have m₁' : (n₁:ℝ)/Fintype.card ι ≤ K/256 := by
    rw [div_le_iff₀ hc0]
    linarith
  have m₂ : (K:ℝ)/2 ≤ n₂/Fintype.card ι := by
    rw [le_div_iff₀ hc0]
    linarith
  have m₂' : (n₂:ℝ)/Fintype.card ι ≤ K := by
    rw [div_le_iff₀ hc0]
    linarith
  set μ₁ : ℝ := n₁/Fintype.card ι with e₁
  set μ₂ : ℝ := n₂/Fintype.card ι with e₂
  have p₁ : 0 < μ₁ := by linarith
  have p₂ : 0 < μ₂ := by linarith
  have hexp {s μ : ℝ} (hμ : 0 < μ) (hs : l*(4*μ) ≤ s^2) :
      8*Fintype.card ι*Real.exp (-(s^2/(4*μ))) ≤ 1 := by
    have h₁ : l ≤ s^2/(4*μ) := (le_div_iff₀ (by positivity)).2 hs
    have h₂ : Real.exp l = 8*Fintype.card ι := by rw [hl,Real.exp_log (by positivity)]
    calc 8*Fintype.card ι*Real.exp (-(s^2/(4*μ))) ≤ Real.exp l*Real.exp (-l) := by
          rw [h₂]
          gcongr
      _ = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have b₁ := hexp (s:=S/16) p₁ (by
    rw [div_pow,hS]
    nlinarith [mul_le_mul_of_nonneg_left m₁' (by linarith : 0 ≤ l)])
  have b₂ := hexp (s:=S) p₂ (by
    rw [hS]
    nlinarith [mul_le_mul_of_nonneg_left m₂' (by linarith : 0 ≤ l)])
  have key := place_share (w:=w) (W:=W) (K:=K) (s₁:=S/16) (s₂:=S) h hn e₁ p₁ (by positivity)
    (by linarith) b₁ hW e₂ p₂ hS0 (by linarith)
    (by nlinarith [Real.exp_pos (-(S^2/(4*μ₂)))])
  have c₁ : (w:ℝ)*((S/16+w)/μ₁) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one p₁]
    have := mul_le_mul_of_nonneg_left hwS hw0
    linarith
  have c₂ : (W:ℝ)*((S+W)/μ₂) ≤ 2*l := by
    rw [← mul_div_assoc,div_le_iff₀ p₂]
    have h₁ : (W:ℝ)*(S+W) ≤ 3*S/16*(S+3*S/16) := by gcongr
    have h₂ := mul_le_mul_of_nonneg_left m₂ (by linarith : 0 ≤ 2*l)
    have h₃ : 0 ≤ (K:ℝ)*l := by positivity
    linarith
  have c₃ : Real.exp (w*((S/16+w)/μ₁))*Real.exp (W*((S+W)/μ₂)) ≤
      3*(8*Fintype.card ι)^2 := by
    have h₁ := (Real.exp_le_exp.2 c₁).trans Real.exp_one_lt_three.le
    have h₂ : Real.exp (W*((S+W)/μ₂)) ≤ (8*(Fintype.card ι:ℝ))^2 := by
      refine (Real.exp_le_exp.2 c₂).trans (le_of_eq ?_)
      rw [two_mul,Real.exp_add,hl,Real.exp_log (by positivity),sq]
    exact mul_le_mul h₁ h₂ (Real.exp_pos _).le (by norm_num)
  rw [show Fintype.card ι*K-1 = n₁+w+(n₂+W) by omega]
  refine key.trans ?_
  have := mul_le_mul_of_nonneg_left c₃ (by positivity : (0:ℝ) ≤ 8*Fintype.card ι)
  refine mul_le_mul_of_nonneg_right (this.trans (le_of_eq ?_)) (Nat.cast_nonneg _)
  ring

/-- The same with a name for the number of sites. -/
lemma early_places {L : ℕ} (hc : Fintype.card ι = L) (h : z ≠ o)
    (hK : 2^21*Real.log (8*L) ≤ K) (hw : 2^21*((w:ℝ)^2*Real.log (8*L)) ≤ K)
    (ha : (L:ℝ)*K/512 ≤ a) (ha' : (a:ℝ) ≤ L*K/256) :
    (L:ℝ)^(L*K-1) ≤ 1536*(L:ℝ)^3*((placeWords (L*K-1) a w K o z).card : ℝ) := by
  subst hc
  exact early_share h rfl hK hw ha ha'

/-- **All places**, with C = 2²². -/
theorem slabPlaces : SlabPlaces := by
  refine ⟨2^22,by norm_num,fun L _ o z K w h hK hw => ?_⟩
  have hc : Fintype.card (ZMod L) = L := ZMod.card L
  have hL : (2:ℝ) ≤ L := by
    have := Fintype.one_lt_card_iff.2 ⟨z,o,h⟩
    rw [hc] at this
    exact_mod_cast this
  let l := Real.log (8*L)
  have hl : l ≤ 2*Real.log (2*L) := by
    have h₁ : l = Real.log 4+Real.log (2*L) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      change Real.log (8*L) = _
      congr 1
      ring
    have h₂ : Real.log 4 ≤ Real.log (2*L) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hK' : 2^21*l ≤ (K:ℝ) := by linarith
  have hw' : 2^21*((w:ℝ)^2*l) ≤ (K:ℝ) := by
    have := mul_le_mul_of_nonneg_left hl (sq_nonneg (w:ℝ))
    linarith
  have hl1 : 1 ≤ l := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_three]
  let q := L*K/1024
  have hq : L*K < 1024*(q+1) := by omega
  have hq' : 1024*q ≤ L*K := by omega
  have hr : (L:ℝ)*K < 1024*(q+1) := by exact_mod_cast hq
  have hr' : 1024*(q:ℝ) ≤ L*K := by exact_mod_cast hq'
  have hbig : 2^22 ≤ (L:ℝ)*K := by nlinarith
  have hq2 : (2048:ℝ) ≤ q := by linarith
  have hq3 : 2048 ≤ q := by exact_mod_cast hq2
  have hsum : ∑ a ∈ Ico (2*q+2) (3*q+2), (L:ℝ)^(L*K-1) ≤
      ∑ a ∈ Ico (2*q+2) (3*q+2), 1536*(L:ℝ)^3*((placeWords (L*K-1) a w K o z).card : ℝ) := by
    refine sum_le_sum fun a ha => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.1 ha
    have h₁' : 2*(q:ℝ)+2 ≤ a := by exact_mod_cast h₁
    have h₂' : (a:ℝ) ≤ 3*q+2 := by exact_mod_cast h₂.le
    exact early_places hc h hK' hw' (by linarith) (by linarith)
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,show 3*q+2-(2*q+2) = q by omega,← mul_sum] at hsum
  have hsub : ∑ a ∈ Ico (2*q+2) (3*q+2), ((placeWords (L*K-1) a w K o z).card : ℝ) ≤
      ∑ a ∈ range (L*K), ((placeWords (L*K-1) a w K o z).card : ℝ) := by
    refine sum_le_sum_of_subset_of_nonneg (fun a ha => mem_range.2 ?_) fun _ _ _ =>
      Nat.cast_nonneg _
    have := (mem_Ico.1 ha).2
    omega
  set T := ∑ a ∈ range (L*K), ((placeWords (L*K-1) a w K o z).card : ℝ)
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hP : (0:ℝ) ≤ (L:ℝ)^(L*K-1) := by positivity
  have hL0 : (0:ℝ) < L := by linarith
  refine le_of_mul_le_mul_left ?_ hL0
  calc (L:ℝ)*(K*(L:ℝ)^(L*K-1)) = (L*K)*(L:ℝ)^(L*K-1) := by ring
    _ ≤ (2048*q)*(L:ℝ)^(L*K-1) := mul_le_mul_of_nonneg_right (by linarith) hP
    _ = 2048*(q*(L:ℝ)^(L*K-1)) := by ring
    _ ≤ 2048*(1536*(L:ℝ)^3*T) := by
        have := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 1536*(L:ℝ)^3)
        linarith
    _ = 3145728*((L:ℝ)^3*T) := by ring
    _ ≤ 2^22*((L:ℝ)^3*T) := by gcongr; norm_num
    _ = L*(2^22*(L:ℝ)^2*T) := by ring

end TetrominoDeposition.Mix
