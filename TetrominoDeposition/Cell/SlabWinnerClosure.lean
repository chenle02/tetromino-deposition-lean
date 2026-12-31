/-
Le Chen. The slab lemma: the path part, the regular region and the tests of one site, as one
list of tests. Book, Chapter 15, L:fixed-slab.
-/
module

public import TetrominoDeposition.Cell.SlabTwoLists
public import TetrominoDeposition.Cell.SlabWinnerNumbers
public import TetrominoDeposition.Cell.SlabList
public import TetrominoDeposition.Cell.SlabRegionNumbers
public import TetrominoDeposition.Cell.SlabAlong
public import TetrominoDeposition.Cell.RouteSize

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical SpatialTest IncrementSupply Traced Slab Rate

universe u

namespace Slab

/-- The sites of a continuation in a regular region. -/
lemma chain_sites {n : Counts} {B : Bits} {s s₁ R : Time} {ℓ k : ℕ} {ρ g h C : ℝ} {i : ℤ}
    {x q : ℕ → ℤ} (hn : good n) (hS : Smooth n B s R i ρ h C) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hs : s₁ ≤ s) (hR : s - R ≤ level s₁ ℓ k) (hch : Chain n B s₁ ℓ k g i x q) {j : ℕ}
    (hj : j ≤ k) : |(x j : ℝ) - i| ≤ C * (k * ℓ + h) := by
  have hl := level_le s₁ ℓ j
  obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.1 (chain_passage hn hch j hj)
  obtain ⟨cs,hcs⟩ := passage_route hn hl hc.symm
  have h₁ := (hS.2 (level s₁ ℓ j) s₁ (hR.trans (level_anti s₁ ℓ hj)) hl hs).2 (x j) i c cs
    (.inr (by rw [sub_self, abs_zero]; exact hρ)) hcs
  have h₂ : |(x j : ℝ) - i| ≤ cs.length := by exact_mod_cast (cell_size hcs).1
  have h₃ : (s₁:ℝ) - level s₁ ℓ j ≤ k*ℓ := by
    have a : s₁ ≤ level s₁ ℓ j + ((j*ℓ : ℕ) : Time) := le_tsub_add
    have a : (s₁:ℝ) ≤ level s₁ ℓ j + ((j*ℓ : ℕ) : ℝ) := by exact_mod_cast a
    have b : ((j*ℓ : ℕ) : ℝ) ≤ ((k*ℓ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right ℓ hj
    push_cast at a b
    linarith
  refine h₂.trans (h₁.trans ?_)
  gcongr

/-- The count of the radii 2^e r at one dyadic size. -/
lemma dyadic_count {r K : ℝ} (hr : 1 ≤ r) (hK : 1 ≤ K) (j : ℕ) :
    {e : ℕ | (2:ℝ)^e * r ≤ 2^j ∧ (2:ℝ)^j ≤ 2 * ((2:ℝ)^e * r)}.encard ≤
      ((⌈K * (1 + (2:ℝ)^j)^K⌉₊ : ℕ) : ℕ∞) := by
  have sub : {e : ℕ | (2:ℝ)^e * r ≤ 2^j ∧ (2:ℝ)^j ≤ 2 * ((2:ℝ)^e * r)} ⊆
      (Finset.range (j+1) : Set ℕ) := by
    rintro e ⟨he,-⟩
    have h₁ : (2:ℝ)^e ≤ 2^j := (le_mul_of_one_le_right (by positivity) hr).trans he
    have h₂ : e ≤ j := (pow_le_pow_iff_right₀ (one_lt_two : (1:ℝ) < 2)).1 h₁
    exact Finset.mem_coe.2 (Finset.mem_range.2 (by omega))
  refine (encard_le_encard sub).trans ?_
  rw [encard_coe_eq_coe_finsetCard, Finset.card_range]
  have h₁ : (((j+1 : ℕ)) : ℝ) ≤ 1 + 2^j := by
    have : ((j:ℕ):ℝ) ≤ 2^j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
    push_cast; linarith
  have b1 : (1:ℝ) ≤ 1 + 2^j := by linarith [show (0:ℝ) < 2^j by positivity]
  have h₂ : (1 + (2:ℝ)^j) ≤ (1 + (2:ℝ)^j)^K := by
    simpa using Real.rpow_le_rpow_of_exponent_le b1 hK
  have h₃ : (1 + (2:ℝ)^j)^K ≤ K * (1 + (2:ℝ)^j)^K := le_mul_of_one_le_left (by linarith) hK
  have : j+1 ≤ ⌈K * (1 + (2:ℝ)^j)^K⌉₊ := by
    exact_mod_cast (h₁.trans (h₂.trans h₃)).trans (Nat.le_ceil _)
  exact_mod_cast this

end Slab

theorem slabWinner : SlabWinnerSupply.{u} := by
  intro α hα hpath hregion I hI hreturn
  obtain ⟨E,C₃,hE,hC₃,hret⟩ := hreturn
  obtain ⟨D,hD,hpath⟩ := hpath C₃ E hC₃ hE
  obtain ⟨C₅,hC₅,hregion⟩ := hregion
  let ρ := min (1/4) (1/(2*D))
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ4 : ρ ≤ 1/4 := min_le_left _ _
  have hρD : ρ * D ≤ 1/2 := by
    calc ρ*D ≤ 1/(2*D)*D := by gcongr; exact min_le_right _ _
      _ = 1/2 := by field_simp
  obtain ⟨η,hη,hη1,hret⟩ := hret ρ hρ hρ4
  refine ⟨I,η,C₃,C₅,hI,hη,hη1,hC₃,hC₅,fun om hom hom1 => ?_⟩
  obtain ⟨Cp,cp,hCp,hcp,hpath⟩ := hpath (om/2) (by linarith) (by linarith)
  let P := 2 + 1/om
  have hP : 2 ≤ P := by simp only [P]; linarith [show 0 < 1/om by positivity]
  have hPo : 1 ≤ P*om := by
    have : P*om = 2*om + 1 := by simp only [P]; field_simp
    linarith
  refine ⟨P+1,by linarith,fun L C₄ hL hC₄ => ?_⟩
  obtain ⟨C,H₁,hC,hH₁,hret⟩ := hret L hL
  obtain ⟨c₀,Kr,cr,H₂,hc₀,hKr,hcr,hH₂,hregion⟩ := hregion om hom hom1 C₄ (P+1) hC₄ (by linarith)
  let m := ((10^5 : ℝ))^(-D)
  have hm : 0 < m := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨H₃,hH₃,hcount⟩ := slab_count hom hom1 hP hPo hm hCp hL
  let c₁ := cp*m/2
  have hc₁ : 0 < c₁ := by positivity
  obtain ⟨Q,hQ,hpoly⟩ := poly_exp (K := Cp) (d := c₁) (β := 1-om) (by linarith) hc₁
    (by linarith)
  let K₁ := Cp*Q
  have hK₁ : 1 ≤ K₁ := one_le_mul_of_one_le_of_one_le hCp hQ
  have hCK : Cp ≤ K₁ := le_mul_of_one_le_right (by linarith) hQ
  refine ⟨min c₀ 1,Kr+(K₁+1)+1,min cr (c₁/2),C,H₁+H₂+H₃,lt_min hc₀ one_pos,by linarith,
    lt_min hcr (by positivity),hC,by linarith,fun h hh => ?_⟩
  have hh₁ : H₁ ≤ h := by linarith
  have hh₂ : H₂ ≤ h := by linarith
  have hh₃ : H₃ ≤ h := by linarith
  have h1 : 1 ≤ h := by linarith
  obtain ⟨b,w,ℓ,hlen,hret⟩ := hret h hh₁
  obtain ⟨b₀,b₁,b₂,w₁,w₂,ℓ₁,b₃,b₄,b₅,b₆⟩ := hlen
  have b₂' : h^(-(1/4) : ℝ) ≤ b :=
    (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)).trans b₂
  let δ := b/10^5
  have hδ : 0 < δ := by positivity
  have hδb : δ ≤ b := div_le_self b₀.le (by norm_num)
  obtain ⟨k,hk,hhk,hkP,k₁,k₂,k₃⟩ := hcount h b (δ^D) ℓ hh₃ b₀ b₁ b₂' ℓ₁ b₃ b₄
    (power_low h1 hD hρD b₂)
  refine ⟨b,w,ℓ,k,⟨b₀,b₁,b₂',w₁,w₂,ℓ₁,b₃,b₄,b₅,b₆⟩,hk,?_⟩
  intro R
  have hRr : (R:ℝ) = k*ℓ + (3*h+5) := by
    simp only [R, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_mul,
      Real.coe_toNNReal _ (show 0 ≤ 3*h+5 by linarith)]
  refine ⟨by rw [hRr]; exact hkP,?_⟩
  intro Ω _ μ _ N M hcl v s s₁ hRs hs₁ hs i
  have hks : ((k*ℓ : ℕ) : Time) ≤ s₁ := by
    rw [← NNReal.coe_le_coe] at hRs ⊢
    rw [hRr] at hRs
    push_cast
    linarith
  have hsR : s - R ≤ level s₁ ℓ k := by
    rw [tsub_le_iff_right]
    have e : level s₁ ℓ k + ((k*ℓ : ℕ) : Time) = s₁ := tsub_add_cancel_of_le hks
    have : level s₁ ℓ k + R = s₁ + (3*h+5).toNNReal := by
      simp only [R]; rw [← add_assoc, e]
    rw [this, ← NNReal.coe_le_coe, NNReal.coe_add,
      Real.coe_toNNReal _ (show 0 ≤ 3*h+5 by linarith)]
    exact hs
  have hlev : ∀ j < k, level s₁ ℓ (j+1) + (ℓ:Time) = level s₁ ℓ j := by
    intro j hj
    rw [← level_succ]
    refine tsub_add_cancel_of_le (le_tsub_of_add_le_left (le_trans ?_ hks))
    rw [← Nat.cast_add]
    exact_mod_cast (show j*ℓ + ℓ ≤ k*ℓ by nlinarith)
  choose W U hW hU hWin hUp hUs using hret Ω μ N M hcl
  let W' : ℕ → ℤ → Set ClockField := fun j x => W (level s₁ ℓ (j+1)) x
  let U' : ℕ → ℤ → Set ClockField := fun j x => U (level s₁ ℓ (j+1)) x
  have hW' : ∀ j < k, ∀ x, IsLocal (box (level s₁ ℓ j) ℓ x (C₃*ℓ)) (W' j x) := fun j hj x => by
    rw [← hlev j hj]; exact hW _ _
  have hU' : ∀ j < k, ∀ x, IsLocal (box (level s₁ ℓ j) ℓ x (C₃*ℓ)) (U' j x) := fun j hj x => by
    rw [← hlev j hj]; exact hU _ _
  -- the path part
  obtain ⟨Fp,hFp,hpath⟩ := hpath Ω μ N M hcl ℓ k ℓ₁ hk s₁ hks i δ h hδ (by linarith) (by linarith)
    k₁ k₂ U' fun j hj x => ⟨hU' j hj x,(hUp _ x).trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (neg_le_neg (by gcongr))))⟩
  let r : ℝ := k*ℓ
  have hr : 1 ≤ r := h1.trans hhk
  have hY : ∀ e : ℕ, r ≤ (2:ℝ)^e*r := fun e =>
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
  obtain ⟨l₁,u₁,z₁,F₁,T₁,hF₁⟩ := list_of_tests (ι := ℕ) (c₀ := 1) (K := K₁) (c := c₁) (h := h)
    (μ := μ) (N := N) (M := M) (s := s) hom hom1 hK₁ hc₁ i (fun e => (2:ℝ)^e*r) (fun _ => s₁)
    (fun _ => i) Fp (fun e => hr.trans (hY e)) (fun e => by rw [one_mul]; exact hhk.trans (hY e))
    (fun _ => hs₁) (fun e => by
      have g : Cp*((2:ℝ)^e*r) ≤ K₁*((2:ℝ)^e*r) := by gcongr
      exact (hFp e).1.mono (box_mono (Real.toNNReal_le_toNNReal g) (by simpa using g)))
    (fun e => by
      refine (hFp e).2.trans (ENNReal.ofReal_le_ofReal ?_)
      have g₁ := k₃ _ (hY e)
      have g₂ := hpoly _ (hr.trans (hY e))
      let Y := (2:ℝ)^e*r
      change Cp*(1+Y)^Cp*Real.exp (-(cp*δ^D*Y^(1-om/2))) ≤ K₁*Real.exp (-(c₁*Y^(1-om)))
      have g₃ : Real.exp (-(cp*δ^D*Y^(1-om/2))) ≤ Real.exp (-(2*c₁*Y^(1-om))) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have := mul_le_mul_of_nonneg_left g₁ hcp.le
        calc 2*c₁*Y^(1-om) = cp*(m*Y^(1-om)) := by simp only [c₁]; ring
          _ ≤ cp*(δ^D*Y^(1-om/2)) := this
          _ = _ := by ring
      calc Cp*(1+Y)^Cp*Real.exp (-(cp*δ^D*Y^(1-om/2)))
          ≤ Cp*(Q*Real.exp (c₁*Y^(1-om)))*Real.exp (-(2*c₁*Y^(1-om))) := by gcongr
        _ = K₁*(Real.exp (c₁*Y^(1-om))*Real.exp (-(2*c₁*Y^(1-om)))) := by
            simp only [K₁]; ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring)
    (fun j => dyadic_count hr hK₁ j)
  -- the regular region
  obtain ⟨l₂,u₂,z₂,F₂,T₂,hF₂⟩ := hregion Ω μ N M hcl h R s i hh₂ (by rw [hRr]; linarith)
    (by rw [hRr]; exact hkP) hRs
  obtain ⟨lev,u,z,F,T,hF⟩ := two_lists (by linarith) hKr (by linarith) T₂ T₁
  refine ⟨lev,u,z,F,W',T,fun j hj x => ⟨hW' j hj x,hWin _ x⟩,?_⟩
  have hall : ∀ᵐ ω ∂μ, ∀ (j : ℕ) (x : ℤ), fieldOf (N ω) (M ω) ∉ U' j x →
      Suitable μ N M I (W' j x) v (level s₁ ℓ (j+1)) ℓ x w b C₃ ω :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun x => hUs _ x
  filter_upwards [(depth_and_good hcl.1).2,hpath,hF₂,hall] with ω hn hp hreg hsuit hω
  obtain ⟨a₁,a₂⟩ := hF _ hω
  have hS := hreg a₁
  refine ⟨hS,fun x q hch => ⟨fun j hj => ?_,?_⟩⟩
  · exact chain_sites hn hS (by positivity) (by linarith) hs₁ hsR hch hj
  · obtain ⟨j,hj,g₁,g₂,g₃⟩ := hp (hF₁ _ a₂) x q hch
    exact ⟨j,hj,hsuit j (x j) g₁,g₂,g₃⟩

end TetrominoDeposition.Cell
