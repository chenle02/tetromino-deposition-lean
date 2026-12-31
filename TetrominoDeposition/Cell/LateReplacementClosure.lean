/-
Le Chen. The slab construction gives a replacement for every counted site away from the cut.
Book, Chapter 15.

A choice is a slab j and a site x. The fields it treats are those for which the
fresh clocks in the box of (j,x) raise the best total with probability at least
the bound. This set is measurable by Fubini, and by L:fixed-slab the choices
cover every counted site when no test fails.
-/
module

public import TetrominoDeposition.Cell.SlabGainClosure
public import TetrominoDeposition.Cell.SlabRedrawReal
public import TetrominoDeposition.Cell.SlabChain
public import TetrominoDeposition.Cell.LateReturnRaise
public import TetrominoDeposition.Cell.PowerReturnSpeed

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply Competition Redraw SpatialTest BoxRedraw Slab

universe u

namespace LateReturn

/-- The budget is larger than the change radius and the number of choices. -/
lemma budget_large {A C D h P₀ R : ℝ} {k : ℕ} (hC : 1 ≤ C) (hD : 0 ≤ D) (hAC : 3*C ≤ A)
    (hAD : D+1 ≤ A) (hAP : 2*P₀ ≤ A) (hh : 1 ≤ h) (hR1 : 1 ≤ R) (hR : R ≤ h^P₀) (hk : (k:ℝ) ≤ R) :
    D*R < FixedCount.budget A h ∧ k*(2*⌊C*R⌋₊+1) ≤ FixedCount.budget A h := by
  have h0 : 0 < h := by linarith
  have hA : 0 ≤ A := by linarith
  have e₁ : R^2 ≤ (1+h)^A := by
    calc R^2 ≤ (h^P₀)^2 := by gcongr
      _ = h^(2*P₀) := by rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; congr 1; push_cast; ring
      _ ≤ h^A := Real.rpow_le_rpow_of_exponent_le hh hAP
      _ ≤ (1+h)^A := Real.rpow_le_rpow h0.le (by linarith) hA
  have e₂ : A*R^2 ≤ FixedCount.budget A h :=
    (mul_le_mul_of_nonneg_left e₁ hA).trans (Nat.le_ceil _)
  constructor
  · have g₁ : (D+1)*R^2 ≤ A*R^2 := by gcongr
    have g₂ : D*R ≤ D*R^2 := by nlinarith [mul_nonneg hD (mul_nonneg (by linarith : 0 ≤ R)
      (sub_nonneg.2 hR1))]
    have g₃ : 0 < R^2 := by positivity
    linarith
  · have g₁ : (⌊C*R⌋₊:ℝ) ≤ C*R := Nat.floor_le (by positivity)
    have g₂ : 1 ≤ C*R := one_le_mul_of_one_le_of_one_le hC hR1
    have g₃ : (k:ℝ)*(2*⌊C*R⌋₊+1) ≤ R*(3*(C*R)) := by
      gcongr
      linarith
    have g₄ : 3*C*R^2 ≤ A*R^2 := by gcongr
    have g₅ : (k:ℝ)*(2*⌊C*R⌋₊+1) ≤ FixedCount.budget A h := by
      calc _ ≤ R*(3*(C*R)) := g₃
        _ = 3*C*R^2 := by ring
        _ ≤ _ := g₄.trans e₂
    exact_mod_cast g₅

/-- A finite set listed by a longer range of indices. -/
lemma list_all {β : Type*} {P : Finset β} {d : ℕ} (hP : P.card ≤ d) {p₀ : β} (h₀ : p₀ ∈ P) :
    ∃ g : Fin d → β, (∀ q, g q ∈ P) ∧ ∀ p ∈ P, ∃ q, g q = p := by
  refine ⟨fun q => if h : q.1 < P.card then (P.equivFin.symm ⟨q.1,h⟩ : β) else p₀,
    fun q => ?_,fun p hp => ?_⟩
  · dsimp only
    split
    · exact Subtype.property _
    · exact h₀
  · let c := P.equivFin ⟨p,hp⟩
    refine ⟨⟨c.1,c.2.trans_le hP⟩,?_⟩
    dsimp only
    rw [dite_eq_left c.2]
    simp only [c, Fin.eta, Equiv.symm_apply_apply]

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- The draws whose new clocks raise the best total. -/
def draws (N : Ω → Counts) (M : Ω → Bits) (t s : Time) (y a i : ℤ) (d : ℕ) (g : ℝ)
    (S : Set ℤ) (a₀ e : Time) : Set (Ω × Ω) :=
  {p | (clocksOf N M p.1,redraw S a₀ e (clocksOf N M p.1) (clocksOf N M p.2)) ∈
    raised t s y a i d g}

omit [IsProbabilityMeasure μ] in
lemma draws_meas (hc : MarkedClocks α μ N M) (t s : Time) (y a i : ℤ) (d : ℕ) (g : ℝ)
    (S : Set ℤ) (a₀ e : Time) : MeasurableSet (draws N M t s y a i d g S a₀ e) := by
  have m := clocks_meas hc
  have m₁ : Measurable fun p : Ω × Ω => clocksOf N M p.1 := m.comp measurable_fst
  have m₂ : Measurable fun p : Ω × Ω => clocksOf N M p.2 := m.comp measurable_snd
  exact (m₁.prodMk ((redraw_meas S a₀ e).comp (m₁.prodMk m₂))) (raised_meas t s y a i d g)

/-- One choice, on the fields where its draws succeed often enough. -/
lemma replacement_of (hc : MarkedClocks α μ N M) {t s : Time} (hst : s ≤ t) {y : ℤ} (hy : 1 ≤ y)
    (a i : ℤ) (d : ℕ) (h η A B : ℝ) (S : Set ℤ) {a₀ e : Time} (hae : a₀ ≤ e) (hes : e ≤ s)
    (G : Set Ω) :
    Replacement μ N M t s y a i d h η A B
      (G ∩ {w | 1 ≤ ENNReal.ofReal (A * Real.exp (A * h^(1-η))) *
        μ (Prod.mk w ⁻¹' draws N M t s y a i d ((B-1)*h) S a₀ e)}) := by
  have m := clocks_meas hc
  refine ⟨fun p => redraw S a₀ e (clocksOf N M p.1) (clocksOf N M p.2),
    draws N M t s y a i d ((B-1)*h) S a₀ e,
    (redraw_meas S a₀ e).comp ((m.comp measurable_fst).prodMk (m.comp measurable_snd)),
    redraw_law hc S hae,draws_meas hc t s y a i d _ S a₀ e,?_⟩
  filter_upwards [search_event hc.1] with w hw hS
  refine ⟨hS.2,Eventually.of_forall fun v hv => ?_⟩
  exact improved_of_raised hw.1 hst hy (redraw_prefix hae hes (field_sites hw.1.1 _) _) hv

omit [IsProbabilityMeasure μ] in
/-- Draws that put the field in W succeed, so the choice treats this field. -/
lemma often {t s : Time} {y a i : ℤ} {d : ℕ} {g : ℝ} {S : Set ℤ} {a₀ e : Time} {w : Ω}
    {W : Set ClockField} {A x z : ℝ} (hA : 1 ≤ A) (hx : z ≤ A*x)
    (hreal : ∀ᵐ v ∂μ, ∃ (n' : Counts) (b' : Bits), good n' ∧ Quiet n' a₀ ∧
      redraw S a₀ e (clocksOf N M w) (clocksOf N M v) = fieldOf n' b')
    (hprob : ENNReal.ofReal (Real.exp (-z)) ≤
      μ {v | redraw S a₀ e (fieldOf (N w) (M w)) (fieldOf (N v) (M v)) ∈ W})
    (hdet : ∀ (n' : Counts) (b' : Bits), good n' → Quiet n' a₀ →
      (∃ f, fieldOf n' b' = redraw S a₀ e (fieldOf (N w) (M w)) f) → fieldOf n' b' ∈ W →
      (fieldOf (N w) (M w),fieldOf n' b') ∈ raised t s y a i d g) :
    1 ≤ ENNReal.ofReal (A * Real.exp (A * x)) *
      μ (Prod.mk w ⁻¹' draws N M t s y a i d g S a₀ e) := by
  have k : ENNReal.ofReal (Real.exp (-z)) ≤ μ (Prod.mk w ⁻¹' draws N M t s y a i d g S a₀ e) := by
    refine hprob.trans (measure_mono_ae ?_)
    filter_upwards [hreal] with v hv hW
    obtain ⟨n',b',hn',hq,he⟩ := hv
    change (clocksOf N M w,redraw S a₀ e (clocksOf N M w) (clocksOf N M v)) ∈
      raised t s y a i d g
    have hW : fieldOf n' b' ∈ W := by rw [← he]; exact hW
    rw [he]
    exact hdet n' b' hn' hq ⟨_,he.symm⟩ hW
  calc (1:ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (A * Real.exp (A*x) * Real.exp (-z)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_assoc, ← Real.exp_add]
      exact one_le_mul_of_one_le_of_one_le hA (Real.one_le_exp (by linarith))
    _ = ENNReal.ofReal (A * Real.exp (A*x)) * ENNReal.ofReal (Real.exp (-z)) :=
      ENNReal.ofReal_mul (by positivity)
    _ ≤ _ := by gcongr

end LateReturn

namespace Slab

lemma level_top {s : Time} {ℓ k j : ℕ} (hk : ((k*ℓ : ℕ) : Time) ≤ s) (hjk : j < k) :
    level s ℓ (j+1) + (ℓ:Time) = level s ℓ j := by
  rw [← level_succ]
  refine tsub_add_cancel_of_le (le_tsub_of_add_le_left (le_trans ?_ hk))
  rw [← Nat.cast_add]
  exact_mod_cast (show j*ℓ + ℓ ≤ k*ℓ by nlinarith)

end Slab

open LateReturn

/-- The hypothesis SlabGain is not used: its proof gives the same bounds without
the condition on coincident launches, and that form is the one needed here. -/
theorem lateReplacementSupply : LateReplacementSupply.{u} := by
  intro α hα hW _
  obtain ⟨I,η,C₃,C₅,-,hη,hη1,-,hC₅,hW⟩ := hW
  refine ⟨η,hη,hη1,fun ω hω hω' => ?_⟩
  obtain ⟨P₀,hP₀,hW⟩ := hW ω hω (by linarith)
  obtain ⟨c₀,K,c,C,H,hc₀,hK,hc,hC,hH,hW⟩ := hW (10^4) (6*C₅) (by norm_num) (by linarith)
  refine ⟨P₀,hP₀,fun P hP => ⟨c₀,K,c,max (max (3*C₅) (6*C₅+1)) (max (2*P₀) (2*C)),hc₀,hK,hc,
    le_max_of_le_left (le_max_of_le_left (by linarith)),fun A hA =>
      ⟨8*10^4+1,H,by norm_num,hH,?_⟩⟩⟩
  obtain ⟨hA₁,hA₂⟩ := max_le_iff.1 hA
  obtain ⟨hAC,hAD⟩ := max_le_iff.1 hA₁
  obtain ⟨hAP,hAC'⟩ := max_le_iff.1 hA₂
  intro Ω _ μ _ N M hm t _ n hn h hh s hs hst a
  have hy : (1:ℤ) ≤ n := by exact_mod_cast hn
  have hh1 : 1 ≤ h := hH.trans hh
  obtain ⟨b,w,ℓ,k,hL,hk,hR,hW⟩ := hW h hh
  obtain ⟨hb,hb1,-,-,hw,hℓ,hLb,hLb',-,hI⟩ := hL
  dsimp only at hR hW
  have hRr : ((((k*ℓ : ℕ) : Time) + (3*h+5).toNNReal : Time) : ℝ) = k*ℓ + (3*h+5) := by
    rw [NNReal.coe_add, NNReal.coe_natCast, Nat.cast_mul,
      Real.coe_toNNReal _ (show 0 ≤ 3*h+5 by linarith)]
  set R : Time := ((k*ℓ : ℕ) : Time) + (3*h+5).toNNReal with hRdef
  have hkℓ : (k:ℝ) ≤ k*ℓ := le_mul_of_one_le_right k.cast_nonneg (by exact_mod_cast hℓ)
  have hRs : R ≤ s := by
    rw [← NNReal.coe_le_coe]
    have g₁ : h^P₀ ≤ h^P := Real.rpow_le_rpow_of_exponent_le hh1 hP
    have g₂ : 0 ≤ h^P := by positivity
    linarith
  have hks : ((k*ℓ : ℕ) : Time) ≤ s := le_self_add.trans hRs
  have hv := Return.speed_nonneg hm hα
  unfold LateSiteReturn
  intro d far i
  obtain ⟨lev,u,z,F,W,hT,hWs,hae⟩ := hW Ω μ N M hm s s hRs le_rfl (by linarith) i
  obtain ⟨hdR,hdc⟩ : 6*C₅*R < d ∧ k*(2*⌊C₅*(R:ℝ)⌋₊+1) ≤ d :=
    budget_large hC₅ (by linarith) hAC hAD hAP hh1 (by linarith [k.cast_nonneg (α := ℝ)]) hR
      (by linarith)
  let m := ⌊C₅*(R:ℝ)⌋₊
  let Q : Finset (ℕ × ℤ) := Finset.range k ×ˢ Finset.Icc (i-m) (i+m)
  have hQ : Q.card ≤ d := by
    refine le_trans (le_of_eq ?_) hdc
    rw [Finset.card_product, Finset.card_range, Int.card_Icc]
    congr 1
    omega
  obtain ⟨p,hp,hp'⟩ := list_all hQ (p₀ := (0,i))
    (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),Finset.mem_Icc.2 (by dsimp only; omega)⟩)
  let G : Set Ω := far i ∩ counted N M t s n a i h ∩
    {w | fieldOf (N w) (M w) ∉ failed s (fun _ => univ) F}
  let box : ℤ → Set ℤ := fun x => {z | |z-x| ≤ (w:ℤ)}
  let g : ℝ := (8*10^4+1-1)*h
  let S : Fin d → Set Ω := fun q => G ∩ {ω | 1 ≤ ENNReal.ofReal (A * Real.exp (A * h^(1-η))) *
    μ (Prod.mk ω ⁻¹' LateReturn.draws N M t s n a i d g (box (p q).2) (level s ℓ ((p q).1+1))
      (level s ℓ ((p q).1+1) + ℓ))}
  have hG : NullMeasurableSet G μ := by
    refine (NullMeasurableSet.inter ?_ (LateGate.counted_null hm hst hy a i h)).inter ?_
    · exact ((((restart_meas (fun _ => s)).comp (clocks_meas hm))
        (LateGate.far_meas t s n a i d)).nullMeasurableSet).congr (LateGate.far_eq hm hst hy a i d)
    · exact ((clocks_meas hm) (LateGate.failure_meas hT)).compl.nullMeasurableSet
  refine ⟨lev,u,z,fun _ => univ,F,S,hT,fun q => ?_,?_,fun q => ?_⟩
  · refine hG.inter (MeasurableSet.nullMeasurableSet ?_)
    exact measurableSet_le measurable_const
      ((measurable_measure_prodMk_left (draws_meas hm t s n a i d g _ _ _)).const_mul _)
  · have sub : (⋃ q, S q) ⊆ G := iUnion_subset fun q => inter_subset_left
    refine eventuallySubset_antisymm_iff.2 ⟨?_,Eventually.of_forall fun ω hω => sub hω⟩
    have hreal : ∀ᵐ ω ∂μ, ∀ (j : ℕ) (x : ℤ), ∀ᵐ v ∂μ, ∃ (n' : Counts) (b' : Bits),
        good n' ∧ Quiet n' (level s ℓ (j+1)) ∧
        redraw (box x) (level s ℓ (j+1)) (level s ℓ (j+1) + ℓ) (clocksOf N M ω)
          (clocksOf N M v) = fieldOf n' b' :=
      ae_all_iff.2 fun j => ae_all_iff.2 fun x =>
        Measure.ae_ae_of_ae_prod (redraw_real hm (box x) le_self_add (level s ℓ (j+1)))
    have hquiet : ∀ᵐ ω ∂μ, ∀ (j : ℕ) (x : ℤ), ¬ ring (N ω) x (level s ℓ (j+1)) :=
      ae_all_iff.2 fun j => ae_all_iff.2 fun x => quiet_at hm.1 x _
    filter_upwards [hae,search_event hm.1,hreal,hquiet] with ω h₁ h₂ h₃ h₄ hω
    obtain ⟨hS,hch⟩ := h₁ hω.2
    obtain ⟨x,q,hxq⟩ := chain_exists h₂.1 (M ω) s ℓ k (show 0 ≤ h by linarith) i
    obtain ⟨hsite,j,hj,hsuit,hx,hq⟩ := hch x q hxq
    have hmem : (j,x j) ∈ Q := by
      have g₁ := hsite j hj.le
      have g₂ : C₅*(k*ℓ+h) ≤ C₅*R := by gcongr; rw [hRr]; linarith
      have g₃ : (x j - i).natAbs ≤ m := by
        refine Nat.le_floor ?_
        rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
        exact g₁.trans g₂
      exact Finset.mem_product.2 ⟨Finset.mem_range.2 hj,Finset.mem_Icc.2 (by dsimp only; omega)⟩
    obtain ⟨r,hr⟩ := hp' _ hmem
    refine mem_iUnion.2 ⟨r,hω,?_⟩
    change 1 ≤ _ * μ (Prod.mk ω ⁻¹' LateReturn.draws N M t s n a i d g (box (p r).2)
      (level s ℓ ((p r).1+1)) (level s ℓ ((p r).1+1) + ℓ))
    rw [hr]
    have hpow : 0 ≤ h^(1-η) := by positivity
    refine often (z := 1.2*ℓ*I b) (by linarith) ?_ (h₃ j (x j)) hsuit.2 ?_
    · have : 2*C*h^(1-η) ≤ A*h^(1-η) := by gcongr
      have : 0 ≤ C*h^(1-η) := by positivity
      linarith
    · intro n' b' hn' hq' hf hW'
      obtain ⟨r₁,r₂⟩ := slab_change hC₅ (10^4) (6*C₅) le_rfl le_rfl (N ω) n' (M ω) b' h₂.1 hn'
        h b _ w ℓ k j hh1 hb hb1 hv hℓ hj hw hLb hLb' s s hRs le_rfl (by linarith) i x q (W j (x j))
        hS hxq hsuit.1 hx hq (quiet_of_ring h₂.1.1 (h₄ j)) hq' hf (hWs j hj (x j)).2 hW'
      refine raised_of_scores h₂.1 hn' hst hy hω.1.2.2 (by linarith)
        (fun z => (r₂ z).1.trans (by simp only [g]; linarith)) fun z hz => (r₂ z).2 ?_
      have : (d:ℝ) ≤ |(i:ℝ)-z| := by exact_mod_cast hz
      rw [abs_sub_comm] at this
      exact hdR.trans_le this
  · have hj : (p q).1 < k := Finset.mem_range.1 (Finset.mem_product.1 (hp q)).1
    exact replacement_of hm hst hy a i d h η A (8*10^4+1) (box (p q).2) le_self_add
      ((level_top hks hj).trans_le (level_le s ℓ _)) G

end TetrominoDeposition.Cell
