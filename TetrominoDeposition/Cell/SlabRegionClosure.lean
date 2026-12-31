/-
Le Chen. The regular region as a list of local tests. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SlabList
public import TetrominoDeposition.Cell.SlabRegionNumbers

@[expose] public section

open Set Filter MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical SpatialTest IncrementSupply Slab

universe u

theorem slabRegion : SlabRegionSupply.{u} := by
  classical
  intro α _ hL
  refine ⟨2*73+1,by norm_num,fun om h0 h1 C₄ Q hC₄ hQ => ?_⟩
  obtain ⟨A,K₁,c₁,hA,hK₁,hc₁,space⟩ := space_test hL h0 h1
  obtain ⟨K₂,hK₂,abs₂⟩ := poly_exp (K := K₁) (d := c₁/2) (β := 1-om) (by linarith) (by linarith)
    (by linarith)
  let G := C₄ + 293
  obtain ⟨K₃,hK₃,count⟩ := count_room (A := A) (G := G) (Q := Q) hA (by simp only [G]; linarith) hQ
  let K := 296 + K₁ * K₂ + K₃
  let c := min (c₁/2) 1
  have k12 : 1 ≤ K₁ * K₂ := one_le_mul_of_one_le_of_one_le hK₁ hK₂
  have k1 : K₁ ≤ K₁ * K₂ := le_mul_of_one_le_right (by linarith) hK₂
  have hc : 0 < c := lt_min (by linarith) one_pos
  refine ⟨1/296,K+1,c/2,296,by norm_num,by simp only [K]; linarith,by linarith,by norm_num,?_⟩
  intro Ω _ μ _ N M hcl h R s i hh hhR hRQ hRs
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
  let ι := (Fin J × Fin J × S) ⊕ (Fin J × S × S × ℕ)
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
  have hP : ∀ e, μ {ω | fieldOf (N ω) (M ω) ∈ F e} ≤
      ENNReal.ofReal (K * Real.exp (-(c * (Y e)^(1-om)))) := by
    rintro (e | e)
    · refine ((hFD e.1 e.2.1 e.2.2).2 α Ω μ N M hcl).2.trans (ENNReal.ofReal_le_ofReal ?_)
      have hy := hx.trans (hYD e.1 e.2.1)
      change Real.exp (-YD e.1 e.2.1) ≤ K * Real.exp (-(c * (YD e.1 e.2.1)^(1-om)))
      refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_))
        (le_mul_of_one_le_left (Real.exp_pos _).le (by simp only [K]; linarith))
      exact (mul_le_of_le_one_left (power hy).1 (min_le_right _ _)).trans (power hy).2
    · refine (((hFS e.1.1 e.2.1 e.2.2.1).2 Ω μ N M hcl).2 e.2.2.2).trans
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
  have hN : ∀ j : ℕ, {e | Y e ≤ 2^j ∧ (2:ℝ)^j ≤ 2 * Y e}.encard ≤
      ((⌈K * (1 + (2:ℝ)^j)^K⌉₊ : ℕ) : ℕ∞) := by
    intro j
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
      · have g₁ : A^(e.2.2.2) ≤ 2^j := by
          refine le_trans (le_mul_of_one_le_left (by positivity) ?_) he
          have := abs_nonneg (((e.2.2.1:ℤ):ℝ) - ((e.2.1:ℤ):ℝ))
          linarith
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
      have w := (Nat.ceil_lt_add_one (show 0 ≤ G * R by simp only [G]; positivity)).le
      have gr : 1 ≤ G * R := one_le_mul_of_one_le_of_one_le (by simp only [G]; linarith) hR1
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
      simp only [x] at this; linarith
    have g := count R h (1 + 2^j) J S.card q hR1 (by linarith) hRQ hX (by linarith) cJ cS cq
    rw [← card] at g
    have b1 : (1:ℝ) ≤ 1 + 2^j := by linarith
    have g' : (T.card:ℝ) ≤ K * (1 + (2:ℝ)^j)^K := by
      refine g.trans (mul_le_mul (by simp only [K]; linarith)
        (Real.rpow_le_rpow_of_exponent_le b1 (by simp only [K]; linarith)) (by positivity)
        (by simp only [K]; linarith))
    exact_mod_cast (Nat.cast_le (α := ℝ)).1 (g'.trans (Nat.le_ceil _))
  obtain ⟨lev,u,z,F',hl,hpass⟩ := list_of_tests (K := K) (c := c) (c₀ := 1/296) (h := h) h0 h1
    (by simp only [K]; linarith) hc (μ := μ) (N := N) (M := M) (s := s) i Y t y F
    (fun e => hx.trans (hY e)) (fun e => by have := hY e; simp only [x] at this; linarith)
    ht hF hP hN
  refine ⟨lev,u,z,F',hl,?_⟩
  have hD : ∀ᵐ ω ∂μ, ∀ (a b : Fin J) (z : ℤ), fieldOf (N ω) (M ω) ∉ FD a b z →
      ¬ chain (N ω) (lo a b) ⌈73 * YD a b⌉₊ z (Ioc (lo a b) (tm b.1)) := by
    simp only [ae_all_iff]
    exact fun a b z => ((hFD a b z).2 α Ω μ N M hcl).1
  have hS : ∀ᵐ ω ∂μ, ∀ (a : ℕ) (y z : ℤ), (∀ j, fieldOf (N ω) (M ω) ∉ FS a y z j) →
      |rest (N ω) (marks (M ω)) (tm a) y - rest (N ω) (marks (M ω)) (tm a) z| ≤
        |(y:ℝ) - z| + x := by
    simp only [ae_all_iff]
    exact fun a y z => ((hFS a y z).2 Ω μ N M hcl).1
  filter_upwards [hD,hS,(depth_and_good hcl.1).2] with ω oD oS hn hω
  have ok := hpass _ hω
  let ρ' := C₄ * R + 73 * (R + x)
  have hρ' : ρ' + (73 * (R + x) + 1) ≤ G * R := by simp only [ρ', G]; nlinarith
  have H : MeshTests (N ω) (M ω) s R i (tm '' Iio J) ρ' x 73 := by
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
  exact H.smooth hn (by norm_num) (by linarith) le_rfl (by simp only [x]; linarith)

end TetrominoDeposition.Cell
