/-
Le Chen. Proof of SiteSlab: the path theorem at every start near i, the regular region from r
down to time zero, and the tests of the slab starts, in one list about (r,i). Book, Chapter
15.
-/
module

public import TetrominoDeposition.Cell.SiteSlabTarget
public import TetrominoDeposition.Cell.SiteSlabNumbers

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical SpatialTest IncrementSupply Traced Slab Rate SiteSlab

universe u

namespace SiteSlab

lemma smooth_radius {n : Counts} {B : Bits} {s R : Time} {i : ℤ} {ρ ρ' h C : ℝ} (hρ : ρ' ≤ ρ)
    (h₁ : Smooth n B s R i ρ h C) : Smooth n B s R i ρ' h C :=
  ⟨fun τ h₂ h₃ y z hy hz => h₁.1 τ h₂ h₃ y z (hy.trans hρ) (hz.trans hρ),
    fun σ τ h₂ h₃ h₄ => ⟨fun y hy => (h₁.2 σ τ h₂ h₃ h₄).1 y (hy.trans hρ),
      fun x y q cs hxy => (h₁.2 σ τ h₂ h₃ h₄).2 x y q cs
        (hxy.imp (fun g => g.trans hρ) fun g => g.trans hρ)⟩⟩

/-- The last slabs of a continuation are one path. -/
lemma chain_below {n : Counts} {B : Bits} {s : Time} {ℓ k : ℕ} {g : ℝ} {i : ℤ} {x q : ℕ → ℤ}
    (hn : good n) (h : Chain n B s ℓ k g i x q) (m : ℕ) : ∀ j, j + m = k →
      passage n (marks B) (level s ℓ k) (level s ℓ j) (x k) (x j) ≠ ⊥ := by
  induction m with
  | zero =>
    rintro j rfl
    exact ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe 0) (passage_stay hn le_rfl))
  | succ m ih =>
    intro j hj
    obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.1 (ih (j+1) (by omega))
    have g := join_bound (b := marks B) hn (level_anti s ℓ (show j+1 ≤ k by omega))
      (level_anti s ℓ j.le_succ) (x := x k) (z := x (j+1)) (y := x j)
    rw [h.2.1 j (by omega), ← hc] at g
    exact ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe (c + q j)) g)

/-- The sites of a continuation that ends at i, in a regular region about i. -/
lemma sites_above {n : Counts} {B : Bits} {r : Time} {ℓ k : ℕ} {ρ g h C : ℝ} {i a : ℤ}
    {x q : ℕ → ℤ} (hn : good n) (hS : Smooth n B r r i ρ h C) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hch : Chain n B r ℓ k g a x q) (hx : x k = i) {j : ℕ} (hj : j ≤ k) :
    |(x j : ℝ) - i| ≤ C * (k * ℓ + h) := by
  have hl := level_anti r ℓ hj
  obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.1 (chain_below hn hch (k-j) j (by omega))
  obtain ⟨cs,hcs⟩ := passage_route hn hl hc.symm
  have h₁ := (hS.2 (level r ℓ k) (level r ℓ j) (by rw [tsub_self]; exact zero_le) hl
    (level_le r ℓ j)).2 (x k) (x j) c cs
    (.inl (by rw [hx, sub_self, abs_zero]; exact hρ)) hcs
  have h₂ : |(x j : ℝ) - x k| ≤ cs.length := by
    rw [abs_sub_comm]; exact_mod_cast (cell_size hcs).1
  have h₃ : (level r ℓ j : ℝ) - level r ℓ k ≤ k*ℓ := by
    have a : r ≤ level r ℓ k + ((k*ℓ : ℕ) : Time) := le_tsub_add
    have a : (r:ℝ) ≤ level r ℓ k + ((k*ℓ : ℕ) : ℝ) := by exact_mod_cast a
    have b : (level r ℓ j : ℝ) ≤ r := by exact_mod_cast level_le r ℓ j
    push_cast at a
    linarith
  rw [hx] at h₂
  refine h₂.trans (h₁.trans ?_)
  gcongr

end SiteSlab

theorem siteSlab : SiteSlabSupply.{u} := by
  intro α hα hpath hregion I hI hreturn
  obtain ⟨c₀,E,C₃,hc₀,hc₀1,hE,hC₃,hret⟩ := hreturn
  obtain ⟨D,hD,hpath⟩ := hpath C₃ E hC₃ hE
  obtain ⟨C₅,hC₅,hregion⟩ := hregion
  let ρ := min (1/4) (1/(6*D))
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ4 : ρ ≤ 1/4 := min_le_left _ _
  have hρD : ρ * (3*D) ≤ 1/2 := by
    calc ρ*(3*D) ≤ 1/(6*D)*(3*D) := by gcongr; exact min_le_right _ _
      _ = 1/2 := by field_simp; norm_num
  obtain ⟨η,hη,hη1,hret⟩ := hret ρ hρ hρ4
  refine ⟨I,η,c₀,C₃,C₅,hI,hη,hη1,hc₀,hc₀1,hC₃,hC₅,fun om hom hom1 => ?_⟩
  obtain ⟨Cp,cp,hCp,hcp,hpath⟩ := hpath (om/2) (by linarith) (by linarith)
  have hom' : 0 < 1/om := by positivity
  refine ⟨2 + 1/om,by linarith,fun P hP₀ L C₄ hL hC₄ => ?_⟩
  have hP : 2 ≤ P := by linarith
  have hPo : 1 ≤ P*om := by
    have g := mul_le_mul_of_nonneg_right hP₀ hom.le
    have e : (2 + 1/om)*om = 2*om + 1 := by field_simp
    linarith
  obtain ⟨C,H₁,hC,hH₁,hret⟩ := hret L hL
  obtain ⟨cr₀,Kr,cr,H₂,hcr₀,hKr,hcr,hH₂,hregion⟩ :=
    hregion om hom hom1 C₄ (P+1) hC₄ (by linarith)
  let m := c₀^D
  have hm : 0 < m := Real.rpow_pos_of_pos hc₀ _
  obtain ⟨H₃,hH₃,hcount⟩ := site_count hom hP hPo hm hCp hL
  let c₁ := cp*m/2
  have hc₁ : 0 < c₁ := by positivity
  obtain ⟨Q,hQ,hpoly⟩ := poly_exp (K := Cp) (d := c₁) (β := 1-om) (by linarith) hc₁
    (by linarith)
  let K₁ := Cp*Q + (4*C₅ + 2)
  have hCQ : 1 ≤ Cp*Q := one_le_mul_of_one_le_of_one_le hCp hQ
  have hCQ' : Cp*Q ≤ K₁ := by simp only [K₁]; linarith
  have hK₁ : 1 ≤ K₁ := hCQ.trans hCQ'
  have hCK : Cp ≤ K₁ := (le_mul_of_one_le_right (by linarith) hQ).trans hCQ'
  refine ⟨min cr₀ 1,Kr+(K₁+1)+1,min cr (c₁/2),C,H₁+H₂+H₃,lt_min hcr₀ one_pos,by linarith,
    lt_min hcr (by positivity),hC,by linarith,fun h hh => ?_⟩
  have hh₁ : H₁ ≤ h := by linarith
  have hh₂ : H₂ ≤ h := by linarith
  have hh₃ : H₃ ≤ h := by linarith
  have h1 : 1 ≤ h := by linarith
  obtain ⟨b,w,ℓ,hlen,hret⟩ := hret h hh₁
  obtain ⟨b₀,b₁,b₂,w₁,w₂,ℓ₁,b₃,b₄,b₅,b₆⟩ := hlen
  have b₂' : h^(-(1/4) : ℝ) ≤ b :=
    (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)).trans b₂
  obtain ⟨k,hk,hPk,hkP,hhP,h5P,k₁,k₂,k₃⟩ := hcount h b ((c₀*b^3)^D) ℓ hh₃ b₀ b₁ b₂' ℓ₁ b₃ b₄
    (SiteSlab.power_low hc₀ h1 hD hρD b₂)
  refine ⟨b,w,ℓ,k,⟨b₀,b₁,b₂',w₁,w₂,ℓ₁,b₃,b₄,b₅,b₆⟩,hPk,hkP,?_⟩
  intro Ω _ μ _ N M hcl v δ r hks hr5 i
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    have g : b^3 ≤ 1 := pow_le_one₀ b₀.le (by linarith)
    calc δ ≤ 1*1 := by dsimp only [δ]; gcongr
      _ = 1 := one_mul 1
  have hlev : ∀ j < k, level r ℓ (j+1) + (ℓ:Time) = level r ℓ j := by
    intro j hj
    rw [← level_succ]
    refine tsub_add_cancel_of_le (le_tsub_of_add_le_left (le_trans ?_ hks))
    rw [← Nat.cast_add]
    exact_mod_cast (show j*ℓ + ℓ ≤ k*ℓ by nlinarith)
  have hrk : (k:ℝ)*ℓ ≤ r := by
    have : (((k*ℓ : ℕ) : Time) : ℝ) ≤ r := by exact_mod_cast hks
    push_cast at this; exact this
  choose W U hW hU hUp hUs using hret Ω μ N M hcl
  let W' : ℕ → ℤ → ℤ → Set ClockField := fun j x => W (level r ℓ (j+1)) x
  let U' : ℕ → ℤ → Set ClockField := fun j x => U (level r ℓ (j+1)) x
  have hU' : ∀ j < k, ∀ x, IsLocal (box (level r ℓ j) ℓ x (C₃*ℓ)) (U' j x) := fun j hj x => by
    rw [← hlev j hj]; exact hU _ _
  let r₀ : ℝ := k*ℓ
  have hhr : h ≤ r₀ := hhP.trans hPk
  have hr₀ : 1 ≤ r₀ := h1.trans hhr
  -- the path part, from every start
  choose Fp hFp hpath using fun a : ℤ => hpath Ω μ N M hcl ℓ k ℓ₁ hk r hks a δ h hδ hδ1
    (by linarith) k₁ k₂ U' fun j hj x => ⟨hU' j hj x,hUp _ x⟩
  let A := C₅*(k*ℓ + h)
  have hA : A ≤ 2*C₅*r₀ := by
    calc A ≤ C₅*(r₀ + r₀) := by dsimp only [A, r₀]; gcongr
      _ = 2*C₅*r₀ := by ring
  have hY : ∀ e : ℕ, r₀ ≤ (2:ℝ)^e*r₀ := fun e =>
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
  obtain ⟨l₁,u₁,z₁,F₁,T₁,hF₁⟩ := list_of_tests (ι := {a : ℤ // |(a:ℝ) - i| ≤ A} × ℕ)
    (c₀ := 1) (K := K₁) (c := c₁) (h := h)
    (μ := μ) (N := N) (M := M) (s := r) hom hom1 hK₁ hc₁ i (fun p => (2:ℝ)^p.2*r₀) (fun _ => r)
    (fun p => p.1.1) (fun p => Fp p.1.1 p.2) (fun p => hr₀.trans (hY p.2))
    (fun p => by rw [one_mul]; exact hhr.trans (hY p.2))
    (fun _ => le_rfl) (fun p => by
      have g : Cp*((2:ℝ)^p.2*r₀) ≤ K₁*((2:ℝ)^p.2*r₀) := by gcongr
      exact (hFp p.1.1 p.2).1.mono (box_mono (Real.toNNReal_le_toNNReal g) (by simpa using g)))
    (fun p => by
      refine (hFp p.1.1 p.2).2.trans (ENNReal.ofReal_le_ofReal ?_)
      have g₁ := k₃ _ (hY p.2)
      have g₂ := hpoly _ (hr₀.trans (hY p.2))
      have hY0 : 0 ≤ (2:ℝ)^p.2*r₀ := by positivity
      change Cp*(1+(2:ℝ)^p.2*r₀)^Cp*Real.exp (-(cp*δ^D*((2:ℝ)^p.2*r₀)^(1-om/2))) ≤ _
      generalize (2:ℝ)^p.2*r₀ = Y at g₁ g₂ hY0 ⊢
      have g₃ : Real.exp (-(cp*δ^D*Y^(1-om/2))) ≤ Real.exp (-(2*c₁*Y^(1-om))) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have := mul_le_mul_of_nonneg_left g₁ hcp.le
        calc 2*c₁*Y^(1-om) = cp*(m*Y^(1-om)) := by simp only [c₁]; ring
          _ ≤ cp*(δ^D*Y^(1-om/2)) := this
          _ = _ := by ring
      calc Cp*(1+Y)^Cp*Real.exp (-(cp*δ^D*Y^(1-om/2)))
          ≤ Cp*(Q*Real.exp (c₁*Y^(1-om)))*Real.exp (-(2*c₁*Y^(1-om))) := by gcongr
        _ = Cp*Q*(Real.exp (c₁*Y^(1-om))*Real.exp (-(2*c₁*Y^(1-om)))) := by ring
        _ = Cp*Q*Real.exp (-(c₁*Y^(1-om))) := by rw [← Real.exp_add]; congr 2; ring
        _ ≤ _ := by gcongr)
    (fun j => start_count hr₀ (by linarith) hA (by simp only [K₁]; linarith) j)
  -- the regular region, down to time zero
  obtain ⟨l₂,u₂,z₂,F₂,T₂,hF₂⟩ := hregion Ω μ N M hcl h r r i hh₂ (hhr.trans hrk)
    (hr5.trans h5P) le_rfl
  obtain ⟨lev,u,z,F,T,hF⟩ := two_lists (by linarith) hKr (by linarith) T₂ T₁
  refine ⟨lev,u,z,F,W',T,fun j hj x y hy => ⟨?_,(hW _ x y hy).2⟩,?_⟩
  · rw [← hlev j hj]; exact (hW _ x y hy).1
  have hall : ∀ᵐ ω ∂μ, ∀ (j : ℕ) (x : ℤ), fieldOf (N ω) (M ω) ∉ U' j x →
      SiteReturn.Suitable μ N M I (W' j x) v (level r ℓ (j+1)) ℓ x w b C₃ (δ*ℓ) ω :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun x => hUs _ x
  filter_upwards [(depth_and_good hcl.1).2,ae_all_iff.2 hpath,hF₂,hall] with ω hn hp hreg hsuit hω
  obtain ⟨a₁,a₂⟩ := hF _ hω
  have hS := smooth_radius (ρ' := C₄*h^P) (by
    have := hPk.trans hrk
    gcongr) (hreg a₁)
  refine ⟨hS,fun x q hx hch => ?_⟩
  have hsite : ∀ j ≤ k, |(x j : ℝ) - i| ≤ C₅*(k*ℓ + h) := fun j hj =>
    SiteSlab.sites_above hn hS (by positivity) (by linarith) hch hx hj
  refine ⟨hsite,?_⟩
  obtain ⟨j,hj,g₁,g₂,g₃⟩ := hp (x 0)
    (fun e => hF₁ _ a₂ (⟨x 0,hsite 0 (Nat.zero_le _)⟩,e)) x q hch
  exact ⟨j,hj,hsuit j (x j) g₁,g₂,g₃⟩

end TetrominoDeposition.Cell
