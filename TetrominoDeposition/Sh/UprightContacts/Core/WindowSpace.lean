/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ WindowSpace,
WindowCount, WindowTests, Silence.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.Prefix
public import TetrominoDeposition.Sh.UprightContacts.LocalTests
public import TetrominoDeposition.Cell.LocalTests
public import TetrominoDeposition.Cell.SlabRegionNumbers
public import TetrominoDeposition.Sh.UprightContacts.Core.ShortClock
public import TetrominoDeposition.Cell.SlabList
public import TetrominoDeposition.Sh.UprightContacts.IntegerDefs
public import TetrominoDeposition.Cell.ContactWait

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical Cell.SpatialTest
open Cell (ClockField fieldOf)

universe u

lemma window_space (hL : BarSpatial.{u}) {om : ℝ} (h0 : 0 < om) (h1 : om < 1) :
    ∃ A K c : ℝ, 1 < A ∧ 1 ≤ K ∧ 0 < c ∧ ∀ (s : Time) (y z : ℤ) (x : ℝ), 1 ≤ x →
      let Y := fun j : ℕ => (|(z:ℝ) - y| + x) * A^j
      ∃ F : ℕ → Set ClockField,
        (∀ j, IsLocal (box s (K * Y j).toNNReal y (K * Y j)) (F j)) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          (∀ᵐ ω ∂P, (∀ j, fieldOf (N ω) full ∉ F j) →
            |continuation (N ω) s y - continuation (N ω) s z| ≤ |(y:ℝ) - z| + x) ∧
          ∀ j, P {ω | fieldOf (N ω) full ∈ F j} ≤
            ENNReal.ofReal (K * (1 + Y j)^K * Real.exp (-(c * (Y j)^(1-om)))) := by
  obtain ⟨_,_,hlocal,_⟩ := hL
  obtain ⟨A,C,c,hA,hC,hc,cover⟩ := hlocal om h0 h1
  refine ⟨A,A+C+1,c,hA,by linarith,hc,fun s y z x hx => ?_⟩
  intro Y
  have hA0 : 0 < A := by linarith
  have hd : 0 ≤ |(z:ℝ) - y| := abs_nonneg _
  have hY : ∀ j, A^j ≤ Y j := fun j => le_mul_of_one_le_left (by positivity) (by linarith)
  have hY1 : ∀ j, 1 ≤ Y j := fun j => (one_le_pow₀ hA.le).trans (hY j)
  have hYd : ∀ j, |(z:ℝ) - y| ≤ Y j := fun j =>
    (show |(z:ℝ) - y| ≤ |(z:ℝ) - y| + x by linarith).trans
      (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hA.le))
  rcases eq_or_ne y z with rfl | hyz
  · refine ⟨fun _ => ∅,fun _ => isLocal_empty _,fun Ω _ P _ N _ => ⟨?_,fun j => by simp⟩⟩
    exact Eventually.of_forall fun ω _ => by simp; linarith
  let i := min y z
  let n := (z - y).natAbs
  have hn : 1 ≤ n := Int.natAbs_pos.2 (sub_ne_zero.2 hyz.symm)
  have hnr : (n:ℝ) = |(z:ℝ) - y| := by
    simp only [n, Nat.cast_natAbs]; push_cast; rfl
  obtain ⟨F,hF,hP⟩ := cover s i n hn 1 x one_pos le_rfl (by linarith)
  have hS : ∀ j, scaleAt (n+x) A j = Y j := fun j => by rw [scaleAt, hnr]
  have hi : |(i:ℝ) - y| ≤ |(z:ℝ) - y| := by
    rcases le_total y z with g | g
    · rw [show i = y from min_eq_left g, sub_self, abs_zero]; exact hd
    · rw [show i = z from min_eq_right g]
  refine ⟨F,fun j => (hF j).mono fun p => ?_,fun Ω _ P _ N h => ⟨?_,fun j => ?_⟩⟩
  · rw [hS]
    refine box_mono (Real.toNNReal_le_toNNReal ?_) ?_ p
    · exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans (hY1 j))
    · nlinarith [hY1 j,hYd j]
  · filter_upwards [(hP Ω P N h).1] with ω hω hno
    have key : |continuation (N ω) s (i+n) - continuation (N ω) s i| ≤ n + x := by
      by_contra hlt
      have bad : BarTest.spatialFailure (N ω) s i n 1 x := by
        unfold BarTest.spatialFailure
        rw [one_mul]
        exact not_le.1 hlt
      obtain ⟨j,hj⟩ := hω bad
      exact hno j hj
    rw [abs_sub_comm (y:ℝ), ← hnr]
    rcases le_total y z with g | g
    · rw [show i = y from min_eq_left g, show y + (n:ℤ) = z by omega, abs_sub_comm] at key
      exact key
    · rw [show i = z from min_eq_right g, show z + (n:ℤ) = y by omega] at key
      exact key
  · have g := (hP Ω P N h).2 j
    rw [hS, Real.one_rpow, mul_one] at g
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    refine ENNReal.ofReal_le_ofReal (g.trans ?_)
    have y0 : 0 < Y j := by linarith [hY1 j]
    have p₁ : (1 + Y j)^C ≤ (1 + Y j)^(A+C+1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have p₂ : (Y j)^(1-om) ≤ Y j * A^(-((j:ℝ)*om)) := by
      rw [sub_eq_add_neg, Real.rpow_add y0, Real.rpow_one]
      refine mul_le_mul_of_nonneg_left ?_ y0.le
      rw [Real.rpow_neg y0.le, Real.rpow_neg hA0.le, Real.rpow_mul hA0.le, Real.rpow_natCast]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (hY j) h0.le)
    have p₃ : Real.exp (-(c * Y j * A^(-((j:ℝ)*om)))) ≤ Real.exp (-(c * (Y j)^(1-om))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left p₂ hc.le
    have q₀ : 0 ≤ (1 + Y j)^C := Real.rpow_nonneg (by linarith) _
    exact mul_le_mul (mul_le_mul (by linarith) p₁ q₀ (by linarith)) p₃ (Real.exp_pos _).le
      (by positivity)

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open Set

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

/-- A depth test uses two mesh times and one site. A spatial comparison
uses one mesh time, two sites, and one index in the geometric sequence. -/
abbrev WindowIndex (J : ℕ) (S : Finset ℤ) :=
  (Fin J × Fin J × ↥S) ⊕ (Fin J × ↥S × ↥S × ℕ)

lemma window_count {A G Q : ℝ} (hA : 1 < A) (hG : 1 ≤ G) (hQ : 1 ≤ Q) :
    ∃ K₃ : ℝ, 1 ≤ K₃ ∧ ∀ (R : Time) (h : ℝ) (i : ℤ), 296 ≤ h → h ≤ R → (R:ℝ) ≤ h^Q →
      let W := ⌈G * R⌉₊
      let S := Finset.Icc (i - (W:ℤ)) (i + W)
      let J := ⌈(R:ℝ)⌉₊ + 2
      ∀ Y : WindowIndex J S → ℝ, (∀ e, h/296 ≤ Y e) →
        (∀ e : Fin J × ↥S × ↥S × ℕ, A^e.2.2.2 ≤ Y (.inr e)) →
        ∀ K : ℝ, K₃ ≤ K → ∀ j : ℕ, {e | Y e ≤ 2^j ∧ (2:ℝ)^j ≤ 2 * Y e}.encard ≤
          ((⌈K * (1 + (2:ℝ)^j)^K⌉₊ : ℕ) : ℕ∞) := by
  classical
  obtain ⟨K₃,hK₃,count⟩ := Cell.Slab.count_room hA hG hQ
  refine ⟨K₃,hK₃,?_⟩
  intro R h i hh hhR hRQ W S J Y hY hpow K hK j
  let ι := WindowIndex J S
  have hR1 : (1:ℝ) ≤ R := by linarith
  rcases eq_empty_or_nonempty {e | Y e ≤ 2^j ∧ (2:ℝ)^j ≤ 2 * Y e} with g | ⟨e₀,he₀,-⟩
  · rw [g]; simp
  let q := ⌊(2:ℝ)^j / (A-1)⌋₊ + 1
  let T : Finset ι := Finset.disjSum Finset.univ
    (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Finset.range q)
  have a1 : 0 < A - 1 := by linarith
  have two : (0:ℝ) < 2^j := by positivity
  have sub : {e | Y e ≤ 2^j ∧ (2:ℝ)^j ≤ 2 * Y e} ⊆ (T : Set ι) := by
    rintro (e | e) ⟨he,-⟩
    · exact Finset.inl_mem_disjSum.2 (Finset.mem_univ _)
    · have g₁ : A^(e.2.2.2) ≤ 2^j := (hpow e).trans he
      have g₂ := one_add_mul_le_pow (show (-2:ℝ) ≤ A - 1 by linarith) e.2.2.2
      rw [show 1 + (A - 1) = A by ring] at g₂
      have g₃ : (e.2.2.2:ℝ) ≤ 2^j / (A-1) := by rw [le_div_iff₀ a1]; linarith
      have g₄ : e.2.2.2 < q := Nat.lt_succ_of_le (Nat.le_floor g₃)
      exact Finset.inr_mem_disjSum.2 (Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_product.2 ⟨Finset.mem_univ _,
          Finset.mem_product.2 ⟨Finset.mem_univ _,Finset.mem_range.2 g₄⟩⟩⟩)
  refine (encard_le_encard sub).trans ?_
  rw [encard_coe_eq_coe_finsetCard]
  have card : T.card = J * J * S.card + J * S.card * S.card * q := by
    refine (Finset.card_disjSum _ _).trans ?_
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe, Finset.card_range]
    ring
  have cS : (S.card:ℝ) ≤ 5 * G * R := by
    have e : S.card = 2 * W + 1 := by simp only [S, Int.card_Icc]; omega
    have w := (Nat.ceil_lt_add_one (show 0 ≤ G * R by positivity)).le
    have gr : 1 ≤ G * R := one_le_mul_of_one_le_of_one_le hG hR1
    rw [e]; push_cast
    change (W:ℝ) ≤ _ at w
    linarith
  have cJ : (J:ℝ) ≤ 4 * R := by
    have w := (Nat.ceil_lt_add_one (show (0:ℝ) ≤ R by linarith)).le
    simp only [J]; push_cast; linarith
  have cq : (q:ℝ) ≤ (1 + 2^j) / (A-1) + 1 := by
    have w := Nat.floor_le (show 0 ≤ (2:ℝ)^j / (A-1) by positivity)
    have : (2:ℝ)^j / (A-1) ≤ (1 + 2^j) / (A-1) := by gcongr; linarith
    simp only [q]; push_cast; linarith
  have hX : h ≤ 296 * (1 + 2^j) := by
    have := (hY e₀).trans he₀
    linarith
  have g := count R h (1 + 2^j) J S.card q hR1 (by linarith) hRQ hX (by linarith) cJ cS cq
  rw [← card] at g
  have b1 : (1:ℝ) ≤ 1 + 2^j := by linarith
  have g' : (T.card:ℝ) ≤ K * (1 + (2:ℝ)^j)^K := by
    refine g.trans (mul_le_mul hK
      (Real.rpow_le_rpow_of_exponent_le b1 hK) (by positivity)
      (by linarith))
  exact_mod_cast (Nat.cast_le (α := ℝ)).1 (g'.trans (Nat.le_ceil _))

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical Cell.SpatialTest
open Cell (ClockField fieldOf)
open Cell.Slab (poly_exp meshTick meshTick_mono depth_test meshTick_near reach_of_chains list_of_tests)
universe u

lemma window_tests (hp : PathMaxima) (hs : ScoreMaxima) (hL : BarSpatial.{u})
    {om C₄ Q : ℝ} (h0 : 0 < om) (h1 : om < 1) (hC₄ : 1 ≤ C₄) (hQ : 1 ≤ Q) :
    ∃ K c : ℝ, 1 ≤ K ∧ 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (N : Ω → Counts), MarkedClocks 1 μ N (fun _ => full) →
      ∀ (h : ℝ) (R s : Time) (i : ℤ), 296 ≤ h → h ≤ R → (R:ℝ) ≤ h^Q → R ≤ s →
        ∃ (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField),
          Cell.Redraw.TestList μ N (fun _ => full) s i om (1/296) K c h lev u z (fun _ => univ) F ∧
          ∀ᵐ ω ∂μ, fieldOf (N ω) full ∉ Cell.Redraw.failed s (fun _ => univ) F →
            RegularWindow (N ω) s R i (C₄ * R) h := by
  classical
  obtain ⟨A,K₁,c₁,hA,hK₁,hc₁,space⟩ := window_space hL h0 h1
  obtain ⟨K₂,hK₂,abs₂⟩ := poly_exp (K := K₁) (d := c₁/2) (β := 1-om) (by linarith) (by linarith)
    (by linarith)
  let G := C₄ + 293
  obtain ⟨K₃,hK₃,count⟩ := window_count (A := A) (G := G) (Q := Q) hA (by simp only [G]; linarith) hQ
  let K := 296 + K₁ * K₂ + K₃
  let c := min (c₁/2) 1
  have k12 : 1 ≤ K₁ * K₂ := one_le_mul_of_one_le_of_one_le hK₁ hK₂
  have k1 : K₁ ≤ K₁ * K₂ := le_mul_of_one_le_right (by linarith) hK₂
  have hc : 0 < c := lt_min (by linarith) one_pos
  refine ⟨K+1,c/2,by simp only [K]; linarith,by linarith,?_⟩
  intro Ω _ μ _ N hcl h R s i hh hhR hRQ _
  have hA0 : 0 < A := by linarith
  have hR1 : (1:ℝ) ≤ R := by linarith
  let x := h/296
  have hx : 1 ≤ x := by simp only [x]; rw [le_div_iff₀ (by norm_num)]; linarith
  have hxR : x ≤ R := by simp only [x]; linarith
  let W := ⌈G * R⌉₊
  let S := Finset.Icc (i - (W:ℤ)) (i + W)
  let J := ⌈(R:ℝ)⌉₊ + 2
  have hW : G * R ≤ W := Nat.le_ceil _
  have mem : ∀ z : ℤ, |(z:ℝ) - i| ≤ G * R → z ∈ S := by
    intro z hz
    have g : |z - i| ≤ (W:ℤ) := by exact_mod_cast hz.trans hW
    rw [abs_le] at g
    exact Finset.mem_Icc.2 (by omega)
  let tm := meshTick s R
  have tmm : Monotone tm := meshTick_mono s R
  let ι := WindowIndex J S
  let lo : Fin J → Fin J → Time := fun a b => tm (min a.1 b.1)
  have lole : ∀ a b, lo a b ≤ tm b.1 := fun a b => tmm (min_le_right _ _)
  let YD : Fin J → Fin J → ℝ := fun a b => (tm b.1:ℝ) - lo a b + x
  have hYD : ∀ a b, x ≤ YD a b := fun a b => by
    have : (lo a b:ℝ) ≤ tm b.1 := by exact_mod_cast lole a b
    simp only [YD]; linarith
  choose FD hFD using fun (a b : Fin J) (z : ℤ) =>
    depth_test.{u} (lole a b) z (hx.trans (hYD a b)) (by simp only [YD]; linarith)
  let YS : ℤ → ℤ → ℕ → ℝ := fun y z j => (|(z:ℝ) - y| + x) * A^j
  have hYS : ∀ y z j, x ≤ YS y z j := fun y z j => by
    have := abs_nonneg ((z:ℝ) - y)
    exact (show x ≤ |(z:ℝ) - y| + x by linarith).trans
      (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hA.le))
  choose FS hFS using fun (a : ℕ) (y z : ℤ) => space (tm a) y z x hx
  let Y : ι → ℝ := Sum.elim (fun p => YD p.1 p.2.1) fun p => YS p.2.1 p.2.2.1 p.2.2.2
  let t : ι → Time := Sum.elim (fun p => tm p.2.1.1) fun p => tm p.1.1
  let y : ι → ℤ := Sum.elim (fun p => p.2.2) fun p => p.2.1
  let F : ι → Set ClockField :=
    Sum.elim (fun p => FD p.1 p.2.1 p.2.2) fun p => FS p.1.1 p.2.1 p.2.2.1 p.2.2.2
  have hY : ∀ e, x ≤ Y e := by
    rintro (e | e)
    · exact hYD _ _
    · exact hYS _ _ _
  have power : ∀ {y : ℝ}, 1 ≤ y → 0 ≤ y^(1-om) ∧ y^(1-om) ≤ y := fun hy =>
    ⟨Real.rpow_nonneg (by linarith) _,
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith)).trans_eq (Real.rpow_one _)⟩
  have ht : ∀ e, t e ≤ s := by
    rintro (e | e) <;> exact min_le_right _ _
  have hF : ∀ e, IsLocal (box (t e) (K * Y e).toNNReal (y e) (K * Y e)) (F e) := by
    rintro (e | e)
    · refine (hFD e.1 e.2.1 e.2.2).1.mono (box_mono (Real.toNNReal_le_toNNReal ?_) ?_)
      · have := hx.trans (hYD e.1 e.2.1)
        change YD e.1 e.2.1 ≤ K * YD e.1 e.2.1
        exact le_mul_of_one_le_left (by linarith) (by simp only [K]; linarith)
      · have := hx.trans (hYD e.1 e.2.1)
        change |((e.2.2:ℤ):ℝ) - ((e.2.2:ℤ):ℝ)| + 296 * YD e.1 e.2.1 ≤ K * YD e.1 e.2.1
        rw [sub_self, abs_zero, zero_add]
        exact mul_le_mul_of_nonneg_right (by simp only [K]; linarith) (by linarith)
    · have := hx.trans (hYS e.2.1 e.2.2.1 e.2.2.2)
      have g : K₁ * YS e.2.1 e.2.2.1 e.2.2.2 ≤ K * YS e.2.1 e.2.2.1 e.2.2.2 :=
        mul_le_mul_of_nonneg_right (by simp only [K]; linarith) (by linarith)
      refine ((hFS e.1.1 e.2.1 e.2.2.1).1 e.2.2.2).mono
        (box_mono (Real.toNNReal_le_toNNReal g) ?_)
      change |((e.2.1:ℤ):ℝ) - ((e.2.1:ℤ):ℝ)| + _ ≤ _
      rw [sub_self, abs_zero, zero_add]
      exact g
  have hP : ∀ e, μ {ω | fieldOf (N ω) full ∈ F e} ≤
      ENNReal.ofReal (K * Real.exp (-(c * (Y e)^(1-om)))) := by
    rintro (e | e)
    · refine ((hFD e.1 e.2.1 e.2.2).2 1 Ω μ N (fun _ => full) hcl).2.trans (ENNReal.ofReal_le_ofReal ?_)
      have hy := hx.trans (hYD e.1 e.2.1)
      change Real.exp (-YD e.1 e.2.1) ≤ K * Real.exp (-(c * (YD e.1 e.2.1)^(1-om)))
      refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_))
        (le_mul_of_one_le_left (Real.exp_pos _).le (by simp only [K]; linarith))
      exact (mul_le_of_le_one_left (power hy).1 (min_le_right _ _)).trans (power hy).2
    · refine (((hFS e.1.1 e.2.1 e.2.2.1).2 Ω μ N hcl.1).2 e.2.2.2).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hy := hx.trans (hYS e.2.1 e.2.2.1 e.2.2.2)
      change K₁ * (1 + YS e.2.1 e.2.2.1 e.2.2.2)^K₁ *
        Real.exp (-(c₁ * (YS e.2.1 e.2.2.1 e.2.2.2)^(1-om))) ≤
          K * Real.exp (-(c * (YS e.2.1 e.2.2.1 e.2.2.2)^(1-om)))
      generalize YS e.2.1 e.2.2.1 e.2.2.2 = v at hy ⊢
      have g₁ := mul_le_mul_of_nonneg_left (abs₂ v hy) (show 0 ≤ K₁ by linarith)
      have g₂ : Real.exp (c₁/2 * v^(1-om)) * Real.exp (-(c₁ * v^(1-om))) =
          Real.exp (-(c₁/2 * v^(1-om))) := by rw [← Real.exp_add]; congr 1; ring
      have g₃ : Real.exp (-(c₁/2 * v^(1-om))) ≤ Real.exp (-(c * v^(1-om))) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (power hy).1))
      calc K₁ * (1 + v)^K₁ * Real.exp (-(c₁ * v^(1-om)))
          ≤ K₁ * (K₂ * Real.exp (c₁/2 * v^(1-om))) * Real.exp (-(c₁ * v^(1-om))) :=
            mul_le_mul_of_nonneg_right g₁ (Real.exp_pos _).le
        _ = K₁ * K₂ * Real.exp (-(c₁/2 * v^(1-om))) := by rw [← g₂]; ring
        _ ≤ K₁ * K₂ * Real.exp (-(c * v^(1-om))) :=
            mul_le_mul_of_nonneg_left g₃ (by linarith)
        _ ≤ K * Real.exp (-(c * v^(1-om))) :=
            mul_le_mul_of_nonneg_right (by simp only [K]; linarith) (Real.exp_pos _).le
  have hN := count R h i hh hhR hRQ Y hY (fun e => by
    change A^e.2.2.2 ≤ (|((e.2.2.1:ℤ):ℝ) - ((e.2.1:ℤ):ℝ)| + x) * A^e.2.2.2
    exact le_mul_of_one_le_left (by positivity)
      (by linarith only [hx,abs_nonneg (((e.2.2.1:ℤ):ℝ) - ((e.2.1:ℤ):ℝ))])) K
    (by simp only [K]; linarith)
  obtain ⟨lev,u,z,F',hl,hpass⟩ := list_of_tests (K := K) (c := c) (c₀ := 1/296) (h := h) h0 h1
    (by simp only [K]; linarith) hc (μ := μ) (N := N) (M := fun _ => full) (s := s) i Y t y F
    (fun e => hx.trans (hY e)) (fun e => by have := hY e; simp only [x] at this; linarith)
    ht hF hP hN
  refine ⟨lev,u,z,F',hl,?_⟩
  have hD : ∀ᵐ ω ∂μ, ∀ (a b : Fin J) (z : ℤ), fieldOf (N ω) full ∉ FD a b z →
      ¬ chain (N ω) (lo a b) ⌈73 * YD a b⌉₊ z (Ioc (lo a b) (tm b.1)) := by
    simp only [ae_all_iff]
    exact fun a b z => ((hFD a b z).2 1 Ω μ N (fun _ => full) hcl).1
  have hS : ∀ᵐ ω ∂μ, ∀ (a : ℕ) (y z : ℤ), (∀ j, fieldOf (N ω) full ∉ FS a y z j) →
      |continuation (N ω) (tm a) y - continuation (N ω) (tm a) z| ≤
        |(y:ℝ) - z| + x := by
    simp only [ae_all_iff]
    exact fun a y z => ((hFS a y z).2 Ω μ N hcl.1).1
  filter_upwards [hD,hS,(depth_and_good hcl.1).2] with ω oD oS hn hω
  have ok := hpass _ hω
  let ρ' := C₄ * R + 73 * (R + x)
  have hρ' : ρ' + (73 * (R + x) + 1) ≤ G * R := by simp only [ρ', G]; nlinarith
  have H : WindowMesh (N ω) s R i (tm '' Iio J) ρ' x := by
    refine ⟨?_,?_,fun τ h₁ h₂ => ?_,?_,?_⟩
    · rintro _ ⟨m,-,rfl⟩
      exact le_min le_self_add tsub_le_self
    · rintro _ ⟨m,-,rfl⟩
      exact min_le_right _ _
    · obtain ⟨m,hm,g₁,g₂,g₃⟩ := meshTick_near h₁ h₂
      exact ⟨_,⟨m,by simp only [mem_Iio, J]; omega,rfl⟩,_,
        ⟨m+1,by simp only [mem_Iio, J]; omega,rfl⟩,g₁,g₂,g₃⟩
    · rintro _ ⟨m,hm,rfl⟩ _ ⟨m',hm',rfl⟩ hac side w hw
      have e : lo ⟨m,hm⟩ ⟨m',hm'⟩ = tm m := (tmm.map_min).trans (min_eq_left hac)
      refine reach_of_chains hac (fun v hv => ?_) side
      have g₁ : (tm m':ℝ) ≤ tm m + R := by
        have : s ≤ tm m + R := tsub_le_iff_right.1 (le_min le_self_add tsub_le_self)
        exact_mod_cast (min_le_right _ _ : tm m' ≤ s).trans this
      have g₂ : 0 ≤ (tm m':ℝ) - tm m := sub_nonneg.2 (by exact_mod_cast hac)
      have g₃ : ((⌈73 * ((tm m':ℝ) - tm m + x)⌉₊ : ℕ) : ℝ) ≤ 73 * (R + x) + 1 := by
        have := (Nat.ceil_lt_add_one (show 0 ≤ 73 * ((tm m':ℝ) - tm m + x) by linarith)).le
        linarith
      have hv' : |(v:ℝ) - w| ≤ (⌈73 * ((tm m':ℝ) - tm m + x)⌉₊ : ℕ) := by exact_mod_cast hv
      have hvS := mem v (by have := abs_sub_le (v:ℝ) w i; linarith)
      have g := oD ⟨m,hm⟩ ⟨m',hm'⟩ v (ok (.inl (⟨m,hm⟩,⟨m',hm'⟩,⟨v,hvS⟩)))
      simp only [YD, e] at g
      exact g
    · rintro _ ⟨m,hm,rfl⟩ y z hy hz
      have up : ∀ {w : ℤ}, |(w:ℝ) - i| ≤ ρ' → w ∈ S := fun hw => mem _ (by linarith)
      exact oS m y z fun j => ok (.inr (⟨m,hm⟩,⟨y,up hy⟩,⟨z,up hz⟩,j))
  exact H.regular hp hs hn (by linarith) le_rfl (by simp only [x]; linarith)

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

open Cell (ClockField fieldOf)
open Cell.Redraw (TestList failed)
open Cell.ContactWait (silentAt silent_local silent_prob)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {s : Time} {om h : ℝ}

lemma mobile_list (hc : MarkedClocks 1 P N (fun _ => full)) (ho : 0 < om)
    (ho' : om < 1) (hh : 1 ≤ h) (hs : h.toNNReal ≤ s) (i : ℤ) :
    ∃ (l : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField),
      TestList P N (fun _ => full) s i om 1 (1+1) (1/2) h l u z (fun _ => univ) F ∧
      ∀ n : Counts, good n → fieldOf n full ∉ failed s (fun _ => univ) F →
        ∃ r ∈ Ioc (s-h.toNNReal) s, ring n (i+1) r := by
  have h0 := zero_le_one.trans hh
  obtain ⟨l,u,z,F,hT,havoid⟩ := Cell.Slab.list_of_tests ho ho'
    (c₀ := 1) (h := h) (K := 1) le_rfl (c := 1) zero_lt_one (μ := P) (N := N)
    (M := fun _ => full) (s := s) i (fun _ : Unit => h) (fun _ => s)
    (fun _ => i+1) (fun _ => silentAt s h.toNNReal i)
    (fun _ => hh) (fun _ => by simp) (fun _ => le_rfl)
    (fun _ => by rw [one_mul]; exact silent_local le_rfl h0 _)
    (fun _ => by
      rw [silent_prob hc hs]
      simp only [show ((1:unitInterval):ℝ) = 1 from rfl,one_mul,Real.coe_toNNReal _ h0]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
        (by simpa using Real.rpow_le_rpow_of_exponent_le hh (show 1-om ≤ 1 by linarith only [ho])))))
    (fun j => by
      refine le_trans (b := (1:ℕ∞)) ?_ ?_
      · exact Set.encard_le_one_iff_subsingleton.mpr (fun _ _ _ _ => Subsingleton.elim _ _)
      · simp only [one_mul,Real.rpow_one]
        exact_mod_cast (show 1 ≤ ⌈1+(2:ℝ)^j⌉₊ from Nat.ceil_pos.mpr (by positivity)))
  refine ⟨l,u,z,F,hT,?_⟩
  intro n hn hx
  have ha := havoid _ hx ()
  have hreg := (Cell.decomposition n hn.1 full).2 true |>.1
  by_contra hnoring
  have hnone : ∀ r ∈ Ioc (s-h.toNNReal) s,
      ¬ cover (Cell.stream true n full) (Cell.marks full) (i+1) r := by
    intro r hr hcov
    exact hnoring ⟨r,hr,((Cell.stream_ring hn.1 full true).mp (Cell.cover_iff.mp hcov)).1⟩
  have he := (Cell.silent_iff hreg tsub_le_self).mp hnone
  apply ha
  change Cell.stream true n full (i+1) s - Cell.stream true n full (i+1) (s-h.toNNReal) = 0
  rw [he,tsub_self]

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
