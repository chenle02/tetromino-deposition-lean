/-
Le Chen. `UniformTouchSurgery` from the tests for the slab (A5), the
supply of good changes (A6) and the price of the failed tests. Book, Chapter 19, L:mix-a19.
-/
module

public import TetrominoDeposition.Mix.TouchWins
public import TetrominoDeposition.Mix.TouchPaths
public import TetrominoDeposition.Mix.CutSwapCount
public import TetrominoDeposition.Mix.SlabTestsTarget
public import TetrominoDeposition.Mix.FailedTestsTarget
public import TetrominoDeposition.Mix.SurgeryClosure

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell

universe v

/-- The length of a slab, the number of slabs and the region are at most powers of h. -/
lemma touch_sizes {h b l γ : ℝ} {P : ℕ} (hh : 1 ≤ h) (hγ : γ ≤ 1) (hb : h ^ (-γ) ≤ b) (hl : 0 ≤ l)
    (hbl : b * l ≤ 2 * 10^10 * h) :
    (⌈h ^ P⌉₊:ℝ) ≤ 2 * h^P ∧ 2*h + 5 + ⌈h ^ P⌉₊ * l ≤ 7*10^10 * h^(P+2) := by
  have h0 : 0 < h := by linarith
  have hP : 1 ≤ h^P := one_le_pow₀ hh
  have n1 : (⌈h ^ P⌉₊:ℝ) ≤ 2 * h^P := by
    linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ h^P)).le]
  have b1 : 1 ≤ b * h := by
    have : h⁻¹ ≤ b := by
      refine le_trans ?_ hb
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hh (by linarith)
    calc (1:ℝ) = h⁻¹ * h := (inv_mul_cancel₀ h0.ne').symm
      _ ≤ b * h := by gcongr
  have l1 : l ≤ 2 * 10^10 * h^2 := by
    calc l = 1 * l := (one_mul l).symm
      _ ≤ (b * h) * l := by gcongr
      _ = (b * l) * h := by ring
      _ ≤ (2 * 10^10 * h) * h := by gcongr
      _ = _ := by ring
  refine ⟨n1,?_⟩
  have h2 : h ≤ h^(P+2) := le_self_pow₀ hh (by omega)
  have h3 : (⌈h ^ P⌉₊:ℝ) * l ≤ 4 * 10^10 * h^(P+2) := by
    calc (⌈h ^ P⌉₊:ℝ) * l ≤ (2 * h^P) * (2 * 10^10 * h^2) := by gcongr
      _ = _ := by ring
  linarith

/-- The slab i+1 ends where the slab i begins, as long as there is room below r₀. -/
lemma touch_next {r₀ l : Time} {i N : ℕ} (hi : i < N) (h : (N:ℝ) * l ≤ r₀) :
    slabTop r₀ l (i+1) + l = slabTop r₀ l i ∧ (r₀:ℝ) - N * l ≤ slabTop r₀ l (i+1) := by
  have h1 : ((i+1 : ℕ):ℝ) * l ≤ N * l :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi) l.coe_nonneg
  have h2 : ((i+1 : ℕ) : ℝ≥0) * l ≤ r₀ := by
    rw [← NNReal.coe_le_coe]; push_cast at h1 ⊢; linarith
  have h3 : (i : ℝ≥0) * l ≤ r₀ := le_trans (by gcongr; omega) h2
  have e1 : (slabTop r₀ l (i+1) : ℝ) = r₀ - ((i+1 : ℕ):ℝ) * l := by
    rw [slabTop, NNReal.coe_sub h2]; push_cast; rfl
  have e2 : (slabTop r₀ l i : ℝ) = r₀ - (i:ℝ) * l := by
    rw [slabTop, NNReal.coe_sub h3]; push_cast; rfl
  constructor
  · rw [← NNReal.coe_inj, NNReal.coe_add, e1, e2]; push_cast; ring
  · rw [e1]; linarith

/-- The choices: a slab i < N and a centre within M of the cut. -/
def touchChoices (r₀ l : Time) (W : ℝ) (N M : ℕ) : Finset SlabChoice := by
  classical
  exact (Finset.range N ×ˢ Finset.Icc (-(M:ℤ)) M).image fun p =>
    ⟨slabTop r₀ l (p.1+1),slabTop r₀ l p.1,p.2,W⟩

lemma touchChoices_card (r₀ l : Time) (W : ℝ) (N M : ℕ) :
    (touchChoices r₀ l W N M).card ≤ N * (2*M+1) := by
  classical
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Finset.card_product, Finset.card_range, Int.card_Icc]
  congr 1
  omega

lemma mem_touchChoices {r₀ l : Time} {W : ℝ} {N M i : ℕ} (hi : i < N) {z : ℤ} {B : ℝ}
    (hz : |(z:ℝ)| ≤ B) (hB : B ≤ M) :
    (⟨slabTop r₀ l (i+1),slabTop r₀ l i,z,W⟩ : SlabChoice) ∈ touchChoices r₀ l W N M := by
  classical
  have h := abs_le.1 (hz.trans hB)
  refine Finset.mem_image.2 ⟨(i,z),Finset.mem_product.2 ⟨Finset.mem_range.2 hi,
    Finset.mem_Icc.2 ⟨?_,?_⟩⟩,rfl⟩
  · exact_mod_cast h.1
  · exact_mod_cast h.2

/-- **The change of clocks after one cut**, from the tests for the slab, the good changes and the
price of the failed tests. -/
theorem touch_surgery (ht : UniformSlabTests.{v}) (hg : UniformGoodChange.{v})
    (hf : FailedTests.{v}) : UniformTouchSurgery.{v} := by
  classical
  obtain ⟨γ₀,w₀,hγ₀,hw₀,hw₁,tests⟩ := ht
  obtain ⟨γ₁,hγ₁,change⟩ := hg
  set γ := min 1 (min γ₀ γ₁) with hγdef
  have hγ : 0 < γ := lt_min one_pos (lt_min hγ₀ hγ₁)
  have hγa : γ ≤ 1 := min_le_left _ _
  have hγb : γ ≤ γ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hγc : γ ≤ γ₁ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η,B,A₁,a₁,H₁,hη,hη1,hB,hA₁,ha₁,hH₁,change⟩ := change γ hγ hγc w₀ hw₀
  refine ⟨η,hη,hη1,fun om hom hom' => ?_⟩
  have hom1 : om < 1 := by linarith
  obtain ⟨P,tests⟩ := tests γ hγ hγb om hom hom1
  obtain ⟨ρ,K,c₀,H₂,n,hρ,hK,hc₀,hH₂,tests⟩ := tests P le_rfl B A₁ a₁ hB (by linarith) ha₁
  obtain ⟨A₂,D,c,hA₂,hD,hc,fail⟩ := hf om hom hom1 ρ K c₀ n hρ hK hc₀
  obtain ⟨C₃,hC₃,poly⟩ := ContactSurgery.poly_exp ((2*P+2 : ℕ):ℝ) (sub_pos.2 hη1)
  let U : ℝ := 7*10^10
  let A : ℝ := 406 * U * C₃ + A₁ + 1 + A₂ + U
  have hU : 1 ≤ U := by norm_num [U]
  have hUC : 0 ≤ 406 * U * C₃ := by positivity
  have hA : 1 ≤ A := by simp only [A]; linarith
  refine ⟨A,D,c,max H₁ H₂,((P+2 : ℕ):ℝ),hA,hD,hc,hH₁.trans (le_max_left _ _),Nat.cast_nonneg _,
    fun S _ X T hT m hm h hh => ?_⟩
  have hha : H₁ ≤ h := (le_max_left _ _).trans hh
  have hhb : H₂ ≤ h := (le_max_right _ _).trans hh
  have h1 : 1 ≤ h := hH₁.trans hha
  have h0 : 0 ≤ h := by linarith
  obtain ⟨b,W,l,hb,hb1,hl,hl',hW0,hW,supply⟩ := change S X h hha
  have hb0 : 0 < b := (Real.rpow_pos_of_pos (by linarith) _).trans_le hb
  set N : ℕ := ⌈h ^ P⌉₊ with hN
  set R : ℝ := slabReach h N l with hR
  have hl0 : (0:ℝ) ≤ l := l.coe_nonneg
  obtain ⟨sN,sR⟩ := touch_sizes (P := P) h1 hγa hb hl0 hl'
  have hN1 : 1 ≤ N := Nat.one_le_ceil_iff.2 (by positivity)
  have hRh : 2*h + 5 ≤ R := by simp only [hR, slabReach]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hRl : (l:ℝ) ≤ R := by
    have : (1:ℝ) * l ≤ N * l := mul_le_mul_of_nonneg_right (by exact_mod_cast hN1) hl0
    simp only [hR, slabReach]; linarith
  have hh2 : h ≤ h^(P+2) := le_self_pow₀ h1 (by omega)
  have hR' : R ≤ U * h^(P+2) := sR
  have hWh : W + 1 ≤ h := by
    refine hW.trans ?_
    have : w₀ * b ≤ 1 := (mul_le_of_le_one_right hw₀.le hb1).trans hw₁
    nlinarith
  let J : ℕ := ⌈3 * (b*l)⌉₊
  have hJ : 3 * (b*l) ≤ J := Nat.le_ceil _
  have hJ' : (J:ℝ) ≤ U * h^(P+2) := by
    have : (J:ℝ) ≤ 3*(b*l) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    simp only [U]; linarith
  have UA : U * h^(P+2) ≤ A * h^(P+2) := by
    gcongr; simp only [A]; linarith
  refine ⟨R,J,by linarith,?_,?_,fun r hr hrT a => ?_⟩
  · rw [Real.rpow_natCast]; exact hR'.trans UA
  · rw [Real.rpow_natCast]; exact hJ'.trans UA
  have hr0 : 0 ≤ r := by linarith
  lift r to ℝ≥0 using hr0
  lift T to ℝ≥0 using (r.coe_nonneg.trans hrT.le)
  have hrp : 0 < r := by rw [← NNReal.coe_pos]; linarith
  have hrT' : r < T := NNReal.coe_lt_coe.1 hrT
  set r₀ : Time := r - h.toNNReal with hr₀
  have er₀ : (r₀:ℝ) = r - h := by
    rw [hr₀, NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.2 (by linarith)), Real.coe_toNNReal _ h0]
  have room : (N:ℝ) * l ≤ r₀ := by
    rw [er₀]; simp only [hR, slabReach] at hr; linarith
  have next (i : ℕ) (hi : i < N) := touch_next hi room
  choose G G1 G2 G3 using fun (i : ℕ) (x₀ : ℤ) => supply (slabTop r₀ l (i+1)) x₀
  obtain ⟨ι,I,x,v,F,f1,f2,f3,f4,found⟩ := tests S X h b W l r hhb hb hb1 hl hl' hW0 hW hr G G1
    (fun i hi x₀ => by
      change X.law.real {ω | boxInput (eClocks X) (sNoise X) (closeSites x₀ (B * l))
        (slabTop r₀ l (i+1)) (slabTop r₀ l i) ω ∈ G i x₀} ≤ _
      rw [← (next i hi).1]
      exact G2 i x₀)
  have paid := fail S X T r hrp hrT.le m hm a h h0 ι I x v f1 f2 F f3 f4
  let bad : Set S := {ω | ∃ L, ∃ j ∈ I L,
    ω ∈ boxFails X (2 ^ L) (r - v j) (F L j) (touchCut X T r m a ω + x j)}
  let Gd : Set S := {ω | ω ∈ touches X T r m a h ∧ ω ∉ bad}
  let M : ℕ := ⌈100 * R⌉₊
  let Cs := touchChoices r₀ l W N M
  have down : ∀ i, slabTop r₀ l (i+1) ≤ slabTop r₀ l i := fun i =>
    tsub_le_tsub_left (by gcongr; omega) _
  have sw : ∀ᵐ ω ∂X.law, ∀ (i : ℕ) (x₀ : ℤ), ∀ᵐ ω' ∂X.law,
      good (swapCounts (closeSites x₀ W) (slabTop r₀ l (i+1)) (slabTop r₀ l i) (eClocks X ω)
        (eClocks X ω')) ∧ ∀ z, IsCadlag (swapNoise (closeSites x₀ W) (slabTop r₀ l (i+1))
          (slabTop r₀ l i) (sNoise X ω) (sNoise X ω') z) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun x₀ => swaps_good X _ (down i)
  have G3' : ∀ᵐ ω ∂X.law, ∀ (i : ℕ) (x₀ : ℤ), _ := ae_all_iff.2 fun i => ae_all_iff.2 (G3 i)
  let E := Real.exp (-A₁ * h ^ (1 - η))
  have count := cutSwapCount S X T r hrp hrT' m hm a Cs J R (ENNReal.ofReal E) Gd (by
    filter_upwards [found, touchPaths S X, fields_good X, sw, G3'] with ω o1 o2 o3 o4 o5 hω
    obtain ⟨p1,p2⟩ := o2 T r hrT'.le m a
    have hk : touchCut X T r m a ω = pathCut X.d (eClocks X ω) (sNoise X ω) T r m (X.d * a) := p1
    obtain ⟨i,hi,x₀,hx,gs,op,ng⟩ := o1 (touchCut X T r m a ω) fun L j hj hb =>
      hω.2 ⟨L,j,hj,hb⟩
    rw [hk] at hx op
    have hi' := next i hi
    refine ⟨_,mem_touchChoices (M := M) (W := W) hi (z := x₀ - pathCut X.d (eClocks X ω)
      (sNoise X ω) T r m (X.d * a)) (by push_cast; exact hx) (Nat.le_ceil _),down i,?_,?_⟩
    · exact tsub_le_self.trans tsub_le_self
    have ng' : boxInput (eClocks X) (sNoise X) (closeSites x₀ (B * l)) (slabTop r₀ l (i+1))
        (slabTop r₀ l (i+1) + l) ω ∉ G i x₀ := by rw [hi'.1]; exact ng
    refine (o5 i x₀ ng').trans (measure_mono_ae ?_)
    filter_upwards [o4 i x₀] with ω' q1 q2
    change ChangeWorks X _ _ x₀ W (b*l) ω ω' at q2
    rw [hi'.1] at q2
    refine change_wins (r₀ := r₀) (ρ := R) (down i) tsub_le_self tsub_le_self hrT'.le h1 hl hW0 hWh
      (by linarith) ?_ (speed_zero_nonneg X) hJ ?_ o3 q1 gs op ((p2 h).1.1 hω.1) q2
    · have : b * l ≤ l := mul_le_of_le_one_left hl0 hb1
      have : 0 ≤ b * l := by positivity
      linarith
    · refine le_trans ?_ hi'.2
      rw [er₀]; simp only [hR, slabReach]; linarith)
  have split : X.law (touches X T r m a h) ≤ X.law Gd + X.law {ω | ω ∈ touches X T r m a h ∧
      ω ∈ bad} := by
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_cases hb : ω ∈ bad
    · exact Or.inr ⟨hω,hb⟩
    · exact Or.inl ⟨hω,hb⟩
  refine split.trans (add_le_add ?_ (paid.trans ?_))
  · -- the number of choices and the chance of success
    have hE : 0 < E := Real.exp_pos _
    set W₀ := ∑ j ∈ Finset.range J, X.law (lastTouches X T r m a j R)
    have cardR : (Cs.card : ℝ) ≤ 406 * U * C₃ * Real.exp (h ^ (1-η)) := by
      have c1 : (Cs.card : ℝ) ≤ N * (2*M+1) := by
        exact_mod_cast touchChoices_card r₀ l W N M
      have c2 : (M:ℝ) ≤ 100 * R + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      have c3 : 1 ≤ U * h^(P+2) := one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ h1)
      have c4 : 2*(M:ℝ)+1 ≤ 203 * (U * h^(P+2)) := by linarith
      calc (Cs.card : ℝ) ≤ N * (2*M+1) := c1
        _ ≤ (2 * h^P) * (203 * (U * h^(P+2))) := by gcongr
        _ = 406 * U * h^(2*P+2) := by ring
        _ ≤ 406 * U * (C₃ * Real.exp (h ^ (1-η))) := by
          gcongr
          have := poly h h1
          rwa [Real.rpow_natCast] at this
        _ = _ := by ring
    have e1 : X.law Gd = ENNReal.ofReal E⁻¹ * (ENNReal.ofReal E * X.law Gd) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hE.le), inv_mul_cancel₀ hE.ne',
        ENNReal.ofReal_one, one_mul]
    rw [e1]
    refine (mul_le_mul_right count _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.2 hE.le)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have e2 : E⁻¹ = Real.exp (A₁ * h ^ (1-η)) := by
      simp only [E]; rw [← Real.exp_neg]; congr 1; ring
    have hhη : 0 ≤ h ^ (1-η) := by positivity
    calc E⁻¹ * (Cs.card : ℝ)
        ≤ Real.exp (A₁ * h ^ (1-η)) * (406 * U * C₃ * Real.exp (h ^ (1-η))) := by rw [e2]; gcongr
      _ = 406 * U * C₃ * Real.exp ((A₁+1) * h ^ (1-η)) := by
        rw [add_mul, one_mul, Real.exp_add]; ring
      _ ≤ A * Real.exp (A * h ^ (1-η)) := by
        gcongr <;> simp only [A] <;> linarith
  · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    simp only [A]; linarith

/-- L:mix-space with L:mix-a19: the recursion for the time near a tie. -/
theorem touch_recursion (ht : UniformSlabTests.{v}) (hg : UniformGoodChange.{v})
    (hf : FailedTests.{v}) : UniformTouchRecursion.{v} :=
  recursion_of_surgery (touch_surgery ht hg hf)

/-- E:mix-5 from the same three inputs. -/
theorem touch_time (ht : UniformSlabTests.{v}) (hg : UniformGoodChange.{v})
    (hf : FailedTests.{v}) : UniformTouchTime.{v} :=
  time_of_surgery (touch_surgery ht hg hf)

end TetrominoDeposition.Mix
