/-
Le Chen. Proof of SiteChange: one piece for each slab and each centre, the change of that
slab, and the return to the original law. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SiteChangeTarget
public import TetrominoDeposition.Cell.SiteChangeScores
public import TetrominoDeposition.Cell.SiteChangeLaw

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply Redraw FixedCount SpatialTest BoxRedraw Slab

universe u

namespace SiteChange

/-- The budget is larger than the change radius and the number of choices. -/
lemma budget_big {A C P h E : ℝ} {k : ℕ} (hC : 1 ≤ C) (hP : 0 ≤ P) (hAC : 19*C ≤ A)
    (hAP : 2*P ≤ A) (hh : 1 ≤ h) (hE0 : 0 ≤ E) (hE : E ≤ 3*h^P) (hk : (k:ℝ) ≤ 2*h^P) :
    2*(3*(C*E)) + 1 ≤ budget A h ∧ k*(2*⌊C*E⌋₊+1) ≤ budget A h := by
  have h0 : 0 < h := by linarith
  have hA : 0 ≤ A := by linarith
  have hu : 1 ≤ h^P := Real.one_le_rpow hh hP
  obtain ⟨u,hu'⟩ : ∃ u, u = h^P := ⟨_,rfl⟩
  rw [← hu'] at hE hk hu
  have e₁ : u^2 ≤ (1+h)^A := by
    calc u^2 = h^(2*P) := by
          rw [hu', ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; congr 1; push_cast; ring
      _ ≤ h^A := Real.rpow_le_rpow_of_exponent_le hh hAP
      _ ≤ (1+h)^A := Real.rpow_le_rpow h0.le (by linarith) hA
  have e₂ : 19*C*u^2 ≤ budget A h := by
    calc 19*C*u^2 ≤ A*(1+h)^A := by gcongr
      _ ≤ _ := Nat.le_ceil _
  have hCE : C*E ≤ 3*(C*u) := by
    calc C*E ≤ C*(3*u) := by gcongr
      _ = _ := by ring
  have hCu : 1 ≤ C*u := one_le_mul_of_one_le_of_one_le hC hu
  have hCu2 : C*u ≤ C*u^2 := by gcongr; exact le_self_pow₀ hu (by norm_num)
  constructor
  · linarith
  · have g₁ : (⌊C*E⌋₊:ℝ) ≤ C*E := Nat.floor_le (by positivity)
    have g₂ : (k:ℝ)*(2*⌊C*E⌋₊+1) ≤ budget A h := by
      calc (k:ℝ)*(2*⌊C*E⌋₊+1) ≤ (2*u)*(7*(C*u)) := by gcongr; linarith
        _ = 14*(C*u^2) := by ring
        _ ≤ _ := by linarith
    exact_mod_cast g₂

end SiteChange

theorem siteChange : SiteChangeSupply.{u} := by
  intro α hα hS
  obtain ⟨I,η,c₀,C₃,C₅,-,hη,hη1,hc₀,hc₀1,-,hC₅,hS⟩ := hS
  refine ⟨η,hη,hη1,fun om hom hom1 => ?_⟩
  obtain ⟨P₀,hP₀,hS⟩ := hS om hom hom1
  refine ⟨P₀,hP₀,fun P hP => ?_⟩
  obtain ⟨c₁,K,c,C,H,hc₁,hK,hc,hC,hH,hS⟩ := hS P hP (10^4) (9*C₅) (by norm_num) (by linarith)
  obtain ⟨A,hA⟩ : ∃ A, A = max (19*C₅) (max (2*P) (2*C)) := ⟨_,rfl⟩
  have hAC : 19*C₅ ≤ A := by rw [hA]; exact le_max_left _ _
  have hAP : 2*P ≤ A := by rw [hA]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hAC' : 2*C ≤ A := by rw [hA]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hA1 : 1 ≤ A := by linarith
  refine ⟨c₁,K,c,A,8*10^4+1,H,hc₁,hK,hc,hA1,by norm_num,hH,fun h hh => ?_⟩
  have hh1 : 1 ≤ h := hH.trans hh
  have hP0 : 0 ≤ P := by linarith
  have hu : 1 ≤ h^P := Real.one_le_rpow hh1 hP0
  have hhP : h ≤ h^P := by
    simpa using Real.rpow_le_rpow_of_exponent_le hh1 (show (1:ℝ) ≤ P by linarith)
  obtain ⟨b,w,ℓ,k,hL,hkP,hkP',hS⟩ := hS h hh
  obtain ⟨hb,hb1,-,-,hw,hℓ,hLb,hLb',-,hI⟩ := hL
  have hRr : ((((k*ℓ : ℕ) : Time)) : ℝ) = k*ℓ := by
    rw [NNReal.coe_natCast, Nat.cast_mul]
  refine ⟨((k*ℓ : ℕ) : Time),by rw [hRr]; exact hkP',?_⟩
  intro Ω _ μ _ N M hm t s hst hs hts y U Z d
  have hv := Return.speed_nonneg hm hα
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Nat.cast_zero, zero_mul] at hkP; linarith
    · exact hk
  have hkℓ : (k:ℝ) ≤ k*ℓ := le_mul_of_one_le_right k.cast_nonneg (by exact_mod_cast hℓ)
  obtain ⟨hd₁,hd₂⟩ : 2*(3*(C₅*(k*ℓ+h))) + 1 ≤ d ∧ k*(2*⌊C₅*(k*ℓ+h)⌋₊+1) ≤ d :=
    SiteChange.budget_big hC₅ hP0 hAC hAP hh1 (by positivity) (by linarith) (by linarith)
  obtain ⟨r,hr⟩ : ∃ r, r = s + ((k*ℓ : ℕ) : Time) := ⟨_,rfl⟩
  have hrr : (r:ℝ) = s + k*ℓ := by rw [hr, NNReal.coe_add, hRr]
  have hsr : s = level r ℓ k := by rw [hr]; exact (add_tsub_cancel_right _ _).symm
  have hkr : ((k*ℓ : ℕ) : Time) ≤ r := by rw [hr]; exact le_add_self
  have hrt : r ≤ t := by rw [← NNReal.coe_le_coe, hrr]; linarith
  refine ⟨fun w => SiteChange.place (N w) (marks (M w)) t s y,SiteChange.place_meas hm hst y,?_,?_⟩
  · filter_upwards [search_event hm.1] with ω hω
    exact SiteChange.place_wins hω.1 hst _ y
  intro i
  obtain ⟨lev,u,z,F,W,hT,hWs,hae⟩ := hS Ω μ N M hm r hkr (by rw [hrr]; linarith) i
  let m := ⌊C₅*(k*ℓ+h)⌋₊
  let Q : Finset (ℕ × ℤ) := Finset.range k ×ˢ Finset.Icc (i-m) (i+m)
  have hQ : Q.card ≤ d := by
    refine le_trans (le_of_eq ?_) hd₂
    rw [Finset.card_product, Finset.card_range, Int.card_Icc]
    congr 1
    omega
  obtain ⟨p,hp,hp'⟩ := LateReturn.list_all hQ (p₀ := (0,i))
    (Finset.mem_product.2 ⟨Finset.mem_range.2 hk,Finset.mem_Icc.2 (by dsimp only; omega)⟩)
  let G : Set Ω := {w | i ∈ U h w} ∩ {w | fieldOf (N w) (M w) ∉ failed r (fun _ => univ) F}
  let bx : ℤ → Set ℤ := fun x => {z | |z-x| ≤ (w:ℤ)}
  let D := SiteChange.good_pair t s y i d h ((8*10^4+1)*h)
  have hD : MeasurableSet D := SiteChange.pair_meas t s y i d h _
  let S : Fin d → Set Ω := fun q => G ∩ {ω | 1 ≤ ENNReal.ofReal (A * Real.exp (A * h^(1-η))) *
    μ (Prod.mk ω ⁻¹' SiteChange.draws N M D (bx (p q).2) (level r ℓ ((p q).1+1))
      (level r ℓ ((p q).1+1) + ℓ))}
  have hG : NullMeasurableSet G μ := (SiteChange.counted_null hm hst y i h).inter
    ((clocks_meas hm) (LateGate.failure_meas hT)).compl.nullMeasurableSet
  rw [← hr]
  refine ⟨lev,u,z,F,S,hT,fun q => ?_,?_,?_⟩
  · refine hG.inter (MeasurableSet.nullMeasurableSet ?_)
    exact measurableSet_le measurable_const
      ((measurable_measure_prodMk_left (SiteChange.draws_meas hm hD _ _ _)).const_mul _)
  · have hreal : ∀ᵐ ω ∂μ, ∀ (j : ℕ) (x : ℤ), ∀ᵐ v ∂μ, ∃ (n' : Counts) (b' : Bits),
        good n' ∧ Quiet n' (level r ℓ (j+1)) ∧
        redraw (bx x) (level r ℓ (j+1)) (level r ℓ (j+1) + ℓ) (clocksOf N M ω)
          (clocksOf N M v) = fieldOf n' b' :=
      ae_all_iff.2 fun j => ae_all_iff.2 fun x =>
        Measure.ae_ae_of_ae_prod (redraw_real hm (bx x) le_self_add (level r ℓ (j+1)))
    filter_upwards [hae,search_event hm.1,hreal] with ω h₁ h₂ h₃
    refine ⟨fun hω => ?_,fun ⟨q,hq⟩ => hq.1⟩
    obtain ⟨hsm,hall⟩ := h₁ hω.2
    have hi : i ∈ FixedCount.sites (N ω) (marks (M ω)) t (level r ℓ k) y h := by
      rw [← hsr]; exact hω.1
    obtain ⟨x,q,e,hxk,hch,he,hle⟩ := SiteChange.chain_of_site h₂.1 hrt hi
    obtain ⟨hsite,j,hj,hsuit,hx,hq⟩ := hall x q hxk hch
    have hmem : (j,x j) ∈ Q := by
      have g₁ := hsite j hj.le
      have g₃ : (x j - i).natAbs ≤ m := by
        refine Nat.le_floor ?_
        rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
        exact g₁
      exact Finset.mem_product.2 ⟨Finset.mem_range.2 hj,Finset.mem_Icc.2 (by dsimp only; omega)⟩
    obtain ⟨q₀,hq₀⟩ := hp' _ hmem
    refine ⟨q₀,hω,?_⟩
    change 1 ≤ _ * μ (Prod.mk ω ⁻¹' SiteChange.draws N M D (bx (p q₀).2)
      (level r ℓ ((p q₀).1+1)) (level r ℓ ((p q₀).1+1) + ℓ))
    rw [hq₀]
    have hpow : 0 ≤ h^(1-η) := by positivity
    refine SiteChange.often (z := 1.2*((ℓ:Time):ℝ)*I b) hA1 ?_ (h₃ j (x j))
      (hsuit.2 (x (j+1)) hx) ?_
    · rw [NNReal.coe_natCast]
      have : 2*C*h^(1-η) ≤ A*h^(1-η) := by gcongr
      have : 0 ≤ C*h^(1-η) := by positivity
      linarith
    · intro n' b' hn' hq' hf hW'
      obtain ⟨hwin,hno⟩ := (hWs j hj (x j) (x (j+1)) hx).2 n' b' hn' hq' hW'
      simp only [NNReal.coe_natCast] at hwin hno
      have hδ : c₀*b^3 ≤ b/2 := by
        have g₁ : b^2 ≤ 1 := pow_le_one₀ hb.le (by linarith)
        have g₂ : b^3 ≤ b/2 := by
          calc b^3 = b*b*b := by ring
            _ ≤ 1*(1/2)*b := by gcongr; linarith
            _ = b/2 := by ring
        calc c₀*b^3 ≤ 1*b^3 := by gcongr
          _ ≤ b/2 := by rw [one_mul]; exact g₂
      have hρ : 3*(C₅*(k*ℓ+h)) ≤ 9*C₅*h^P := by
        calc 3*(C₅*(k*ℓ+h)) ≤ 3*(C₅*(3*h^P)) := by gcongr; linarith
          _ = _ := by ring
      obtain ⟨r₁,r₂⟩ := SiteChange.change hC₅ h₂.1 hn' hh1 hb hv hj hw hLb hLb' hδ hkr hrt hρ hsm
        hch hsite he hle hsuit.1 hq hf hwin hno
      rw [← hsr] at r₁ r₂
      have hA0 : 0 ≤ 3*(C₅*(k*ℓ+h)) := by positivity
      refine ⟨(SiteChange.placed_line hn' hst b' y i d).2 ?_,?_⟩
      · have g := r₁ _ (SiteChange.place_wins hn' hst (marks b') y)
        rw [abs_sub_comm] at g
        have g : |(i:ℝ) - SiteChange.place n' (marks b') t s y| ≤ d := by linarith
        exact_mod_cast g
      · change SiteChange.number t s y h (fieldOf (N ω) (M ω)) ≤
          SiteChange.number t s y ((8*10^4+1)*h) (fieldOf n' b') + d
        rw [SiteChange.number_line h₂.1 hst, SiteChange.number_line hn' hst]
        exact_mod_cast SiteChange.count_change hn' hst hA0 hd₁ r₂
  · intro p' hp'' G₀ hG₀ j q
    have hj : (p q).1 < k := Finset.mem_range.1 (Finset.mem_product.1 (hp q)).1
    exact SiteChange.pay hm hst y i d j h _ (bx (p q).2) le_self_add
      (((level_top hkr hj).trans_le (level_le r ℓ _)).trans hp'') hG₀ ENNReal.ofReal_ne_top
      fun ω hω => hω.2

end TetrominoDeposition.Cell
