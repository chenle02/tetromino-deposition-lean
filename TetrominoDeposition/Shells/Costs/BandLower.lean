/-
Le Chen. The lower cost bound for all times and sites of one box. Book, Chapter 16
(E:tt-band, lower half).
-/
module

public import TetrominoDeposition.Shells.Costs.Bridges
public import TetrominoDeposition.Shells.Costs.Duration

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Costs

open Graphical (Counts)
open Variables (Scales)
open Tilted (TiltBound)

universe u

/-- A union of a polynomial number of events with stretched exponential bounds. -/
lemma absorb {c ν ν' : ℝ} (hc : 0 < c) (hν : 0 < ν) (hν' : ν ≤ ν') (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ M : ℝ, 1 ≤ M →
      M^n*Real.exp (-(c*M^ν')) ≤ A*Real.exp (-(c/2*M^ν)) := by
  obtain ⟨A,hA,hd⟩ := Tilted.power_decay (half_pos hc) hν n
  refine ⟨A,hA,fun M hM => ?_⟩
  have h₁ : M^ν ≤ M^ν' := Real.rpow_le_rpow_of_exponent_le hM hν'
  have h₂ : Real.exp (-(c*M^ν')) ≤ Real.exp (-(c/2*M^ν))*Real.exp (-(c/2*M^ν)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left h₁ hc.le
    linarith only [this]
  calc _ ≤ M^n*(Real.exp (-(c/2*M^ν))*Real.exp (-(c/2*M^ν))) := by gcongr
    _ = (M^n*Real.exp (-(c/2*M^ν)))*Real.exp (-(c/2*M^ν)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hd M hM) (Real.exp_pos _).le

theorem band_lower {α : unitInterval} {S : Scales} {v : ℝ → ℝ} (h : Dual.Standing S v)
    (hT : TiltBound.{u} α S v) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Cell.Bits} (hm : MarkedClocks α P N B)
    (hj : ShortJoin (P.prod P) (Prod.map (Cell.stored N B) (Cell.stored N B)) S.B (v 0))
    {Q ξ : ℝ} (hQ : 0 < Q) (hξ : 0 < ξ) :
    ∃ C c ν M₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧ 1 ≤ M₀ ∧ S.t₀ ≤ r₀ ∧
      ∀ M r e z : ℝ, M₀ ≤ M → r₀ ≤ r →
        (P.prod P).real {w | ¬ ∀ (a b : Layer) (p : History), IsLayer none a → IsLayer none b →
          e ≤ time a → time a ≤ e+M*r → M*r ≤ time b-time a → time b-time a ≤ 2*(M*r) →
          p.Across (Prod.map (Cell.stored N B) (Cell.stored N B) w) none a b →
          |(p.start:ℝ)-z| ≤ Q*M*S.B r^2 → |(p.displacement:ℝ)| ≤ Q*M*S.B r^2 →
          (time b-time a)*Dual.phi v (p.displacement/(time b-time a))-ξ*M*S.B r ≤
            p.cost (v 0)} ≤ C*Real.exp (-(c*M^ν)) := by
  classical
  obtain ⟨C₁,c₁,ν₁,M₁,hC₁,hc₁,hν₁,hM₁,hbr⟩ := bridges h hj (Q := 2*Q) (ξ := ξ/8)
    (by positivity) (by positivity)
  obtain ⟨C₂,c₂,K₀,r₁,hC₂,hc₂,hK₀,hr₁,hlow⟩ := lower_bins h hT (D := Q) (Q := Q) (ξ := ξ/24)
    hQ hQ.le (by positivity)
  obtain ⟨G,r₂,hG,hr₂,hdur⟩ := duration_cost h (Q := Q) (ξ := ξ/8) hQ.le (by positivity)
  let ν := min ν₁ 1
  have hν : 0 < ν := lt_min hν₁ one_pos
  obtain ⟨A₁,hA₁,ha₁⟩ := absorb hc₁ hν (min_le_left ν₁ 1) 0
  obtain ⟨A₂,hA₂,ha₂⟩ := absorb hc₂ hν (min_le_right ν₁ 1) 1
  let c := min (c₁/2) (c₂/2)
  have hc : 0 < c := by positivity
  refine ⟨C₁*A₁+8*C₂*A₂,c,ν,max M₁ (max K₀ ((16*G/ξ)^2)),max r₁ r₂,by positivity,hc,hν,
    hM₁.trans (le_max_left _ _),hr₁.trans (le_max_left _ _),?_⟩
  intro M r e z hM hr
  have hMM₁ : M₁ ≤ M := (le_max_left _ _).trans hM
  have hMK : K₀ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hMG : (16*G/ξ)^2 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM1 : 1 ≤ M := hM₁.trans hMM₁
  have hM₀ : 0 < M := by linarith only [hM1]
  have hr₁' : r₁ ≤ r := (le_max_left _ _).trans hr
  have hr₂' : r₂ ≤ r := (le_max_right _ _).trans hr
  have hrt : S.t₀ ≤ r := hr₁.trans hr₁'
  have hr₀ : 0 < r := h.t₀_pos.trans_le hrt
  have hB := h.B_pos hr₀
  have hW : 0 < S.B r^2 := pow_pos hB 2
  set s := √M with hs
  have hs₁ : 1 ≤ s := Real.one_le_sqrt.mpr hM1
  have hs₀ : 0 < s := by linarith only [hs₁]
  have hss : s*s = M := Real.mul_self_sqrt hM₀.le
  have hsM : s ≤ M := by
    have := mul_le_mul_of_nonneg_left hs₁ hs₀.le
    linarith only [this,hss]
  have hsG : 4*G*s ≤ ξ/4*M := by
    have h₁ := Real.sqrt_le_sqrt hMG
    rw [Real.sqrt_sq (by positivity),div_le_iff₀ hξ] at h₁
    have := mul_le_mul_of_nonneg_right h₁ hs₀.le
    have e : ξ/4*M = ξ/4*(s*s) := by rw [hss]
    rw [e]
    linarith only [this]
  let l := s*r
  have hl₀ : 0 < l := by positivity
  have hlM : l ≤ M*r := mul_le_mul_of_nonneg_right hsM hr₀.le
  have hsl : s*l = M*r := by simp only [l]; rw [← mul_assoc,hss]
  -- the grid
  let κ : ℕ × ℕ → ℝ := fun i => ((i.2:ℝ)-i.1+3)*s
  let I := (Finset.range (⌊s⌋₊+1) ×ˢ Finset.range (⌊3*s⌋₊+1)).filter fun i => M ≤ κ i
  let f := Prod.map (Cell.stored N B) (Cell.stored N B)
  let E₀ : Set (Ω × Ω) := {w | ¬ ∀ (a b : Layer) (x : ℤ), IsLayer none a → IsLayer none b →
    e-l ≤ time a → time a ≤ e-l+8*M*r → √M*r ≤ time b-time a →
    time b-time a ≤ 2*(√M*r) → |(x:ℝ)-z| ≤ 2*Q*M*S.B r^2 →
    Connected (f w) (v 0) a b x x (ξ/8*M*S.B r)}
  let E : ℕ × ℕ → Set (Ω × Ω) := fun i => {w | ¬ ∀ (a b : Layer) (o : History),
    IsLayer none a → IsLayer none b → time a = e+i.1*l-l → time b = e+i.1*l-l+κ i*r →
    o.Across (f w) none a b → |(o.start:ℝ)-z| ≤ Q*κ i*S.B r^2 →
    |(o.displacement:ℝ)| ≤ Q*(κ i*S.B r^2) →
    κ i*r*Dual.phi v (o.displacement/(κ i*r))-ξ/24*κ i*S.B r ≤ o.cost (v 0)}
  have q₀ : (P.prod P).real E₀ ≤ C₁*Real.exp (-(c₁*M^ν₁)) := hbr M r (e-l) z hMM₁ hrt
  have q₁ : ∀ i ∈ I, (P.prod P).real (E i) ≤ C₂*Real.exp (-(c₂*M^(1:ℝ))) := by
    intro i hi
    have hκ := (Finset.mem_filter.mp hi).2
    refine (hlow Ω P N B hm (κ i) r (e+i.1*l-l) z (hMK.trans hκ) hr₁').trans ?_
    rw [Real.rpow_one]
    gcongr
  have incl : {w | ¬ ∀ (a b : Layer) (p : History), IsLayer none a → IsLayer none b →
      e ≤ time a → time a ≤ e+M*r → M*r ≤ time b-time a → time b-time a ≤ 2*(M*r) →
      p.Across (f w) none a b → |(p.start:ℝ)-z| ≤ Q*M*S.B r^2 →
      |(p.displacement:ℝ)| ≤ Q*M*S.B r^2 →
      (time b-time a)*Dual.phi v (p.displacement/(time b-time a))-ξ*M*S.B r ≤
        p.cost (v 0)} ⊆ E₀ ∪ ⋃ i ∈ I, E i := by
    intro w hw
    by_contra hn
    rw [mem_union,not_or] at hn
    obtain ⟨g₀,g₁⟩ := hn
    have g₀ := not_not.mp g₀
    refine hw fun a b p ha hb t₁ t₂ t₃ t₄ hp hx hd => ?_
    obtain ⟨i,hi,hi₁,hi₂⟩ := time_index (R := s) hl₀ t₁ (by rw [hsl]; exact t₂)
    obtain ⟨j,hj,hj₁,hj₂⟩ := time_index (h := l) (e := e) (s := time b) (R := 3*s) hl₀
      (by linarith only [t₁,t₃,mul_pos hM₀ hr₀]) (by rw [mul_assoc,hsl]; linarith only [t₂,t₄])
    have eκ : κ (i,j)*r = (e+j*l+2*l)-(e+i*l-l) := by simp only [κ,l]; ring
    have hκ₁ : (time b-time a)+2*l ≤ κ (i,j)*r := by
      rw [eκ]; linarith only [hi₁,hj₂]
    have hκ₂ : κ (i,j)*r ≤ (time b-time a)+4*l := by
      rw [eκ]; linarith only [hi₂,hj₁]
    have hκM : M ≤ κ (i,j) := le_of_mul_le_mul_right (by linarith only [hκ₁,t₃,hl₀]) hr₀
    have hκ₆ : κ (i,j) ≤ 6*M := le_of_mul_le_mul_right (by linarith only [hκ₂,t₄,hlM]) hr₀
    have hκ₀ : 0 < κ (i,j) := hM₀.trans_le hκM
    have hmem : (i,j) ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hκM⟩
    have g₁ := not_not.mp fun hh => g₁ (mem_biUnion hmem hh)
    have hMW : 0 ≤ Q*M*S.B r^2 := by positivity
    have hy : |(p.finish:ℝ)-z| ≤ 2*Q*M*S.B r^2 := by
      have e₁ : (p.finish:ℝ)-z = p.displacement+(p.start-z) := by
        simp only [History.displacement]; push_cast; ring
      rw [e₁]
      exact (abs_add_le _ _).trans (by linarith only [hx,hd])
    have hi₀ : 0 ≤ (i:ℝ)*l := by positivity
    have hl' : √M*r = l := rfl
    have b₁ := g₀ (before (e+i*l-l)) a p.start (.inl rfl) ha
      (by change e-l ≤ e+i*l-l; linarith only [hi₀])
      (by change e+i*l-l ≤ e-l+8*M*r; linarith only [hi₁,t₂,mul_pos hM₀ hr₀])
      (by rw [hl']; change l ≤ time a-(e+i*l-l); linarith only [hi₁])
      (by rw [hl']; change time a-(e+i*l-l) ≤ 2*l; linarith only [hi₂])
      (by linarith only [hx,hMW])
    have b₂ := g₀ b (before (e+j*l+2*l)) p.finish hb (.inl rfl)
      (by linarith only [t₁,t₃,mul_pos hM₀ hr₀,hl₀])
      (by linarith only [t₂,t₄,hlM,mul_pos hM₀ hr₀])
      (by rw [hl']; change l ≤ e+j*l+2*l-time b; linarith only [hj₂])
      (by rw [hl']; change e+j*l+2*l-time b ≤ 2*l; linarith only [hj₁]) hy
    obtain ⟨o,ho,ho₁,ho₂,ho₃⟩ := connected_join (connected_join b₁
      ⟨p,hp,rfl,rfl,le_rfl⟩) b₂
    have hod : o.displacement = p.displacement := by
      simp only [History.displacement,ho₁,ho₂]
    have hQκ : Q*M*S.B r^2 ≤ Q*κ (i,j)*S.B r^2 := by gcongr
    have g := g₁ (before (e+i*l-l)) (before (e+j*l+2*l)) o (.inl rfl) (.inl rfl) rfl
      (by change e+j*l+2*l = e+i*l-l+κ (i,j)*r; rw [eκ]; ring) ho
      (by rw [ho₁]; exact hx.trans hQκ)
      (by rw [hod,← mul_assoc]; exact hd.trans hQκ)
    rw [hod] at g
    -- the change of duration
    have ht : 0 < time b-time a := (mul_pos hM₀ hr₀).trans_le t₃
    have vel : ∀ t : ℝ, M*r ≤ t → |(p.displacement:ℝ)/t| ≤ Q*S.u r := by
      intro t htM
      have ht' := (mul_pos hM₀ hr₀).trans_le htM
      rw [abs_div,abs_of_pos ht',div_le_iff₀ ht',Dual.u_eq]
      calc _ ≤ Q*M*S.B r^2 := hd
        _ = Q*(S.B r^2/r)*(M*r) := by field_simp
        _ ≤ _ := by gcongr
    have hu := hdur r (time b-time a) (κ (i,j)*r) p.displacement hr₂' ht (by positivity)
      (vel _ t₃) (vel _ (mul_le_mul_of_nonneg_right hκM hr₀.le))
    have hab : |κ (i,j)*r-(time b-time a)| ≤ 4*l :=
      abs_le.mpr ⟨by linarith only [hκ₁,hl₀],by linarith only [hκ₂]⟩
    have herr : (ξ/8*(time b-time a)+G*|κ (i,j)*r-(time b-time a)|)/r*S.B r ≤
        ξ/2*M*S.B r := by
      refine mul_le_mul_of_nonneg_right ?_ hB.le
      rw [div_le_iff₀ hr₀]
      have h₁ := mul_le_mul_of_nonneg_left hab hG.le
      have h₂ := mul_le_mul_of_nonneg_left t₄ (by positivity : 0 ≤ ξ/8)
      have h₃ := mul_le_mul_of_nonneg_right hsG hr₀.le
      have h₄ : G*(4*l) = 4*G*s*r := by simp only [l]; ring
      linarith only [h₁,h₂,h₃,h₄]
    have hκB : ξ/24*κ (i,j)*S.B r ≤ ξ/4*M*S.B r := by
      refine mul_le_mul_of_nonneg_right ?_ hB.le
      have := mul_le_mul_of_nonneg_left hκ₆ (by positivity : 0 ≤ ξ/24)
      linarith only [this]
    linarith only [g,ho₃,hu,herr,hκB]
  have hcard : (I.card:ℝ) ≤ 8*M := by
    have h₁ : (I.card:ℝ) ≤ ((⌊s⌋₊+1)*(⌊3*s⌋₊+1):ℕ) := by
      have := Finset.card_filter_le (Finset.range (⌊s⌋₊+1) ×ˢ Finset.range (⌊3*s⌋₊+1))
        fun i => M ≤ κ i
      rw [Finset.card_product,Finset.card_range,Finset.card_range] at this
      exact_mod_cast this
    refine h₁.trans ?_
    push_cast
    have h₂ := Nat.floor_le hs₀.le
    have h₃ := Nat.floor_le (by positivity : 0 ≤ 3*s)
    calc _ ≤ (2*s)*(4*s) := by
          apply mul_le_mul _ _ (by positivity) (by positivity)
          · linarith only [h₂,hs₁]
          · linarith only [h₃,hs₁]
      _ = 8*M := by rw [← hss]; ring
  have hexp : ∀ c' : ℝ, c ≤ c' → Real.exp (-(c'*M^ν)) ≤ Real.exp (-(c*M^ν)) := by
    intro c' hc'
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg hM₀.le _)
  have f₁ := ha₁ M hM1
  have f₂ := ha₂ M hM1
  rw [pow_zero,one_mul] at f₁
  rw [pow_one] at f₂
  calc _ ≤ (P.prod P).real (E₀ ∪ ⋃ i ∈ I, E i) := measureReal_mono incl (measure_ne_top _ _)
    _ ≤ (P.prod P).real E₀+∑ i ∈ I, (P.prod P).real (E i) :=
        (measureReal_union_le _ _).trans
          (add_le_add le_rfl (measureReal_biUnion_finset_le _ _))
    _ ≤ C₁*Real.exp (-(c₁*M^ν₁))+∑ _i ∈ I, C₂*Real.exp (-(c₂*M^(1:ℝ))) :=
        add_le_add q₀ (Finset.sum_le_sum q₁)
    _ = C₁*Real.exp (-(c₁*M^ν₁))+I.card*(C₂*Real.exp (-(c₂*M^(1:ℝ)))) := by
        rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ C₁*Real.exp (-(c₁*M^ν₁))+8*M*(C₂*Real.exp (-(c₂*M^(1:ℝ)))) := by gcongr
    _ = C₁*Real.exp (-(c₁*M^ν₁))+8*C₂*(M*Real.exp (-(c₂*M^(1:ℝ)))) := by ring
    _ ≤ C₁*(A₁*Real.exp (-(c₁/2*M^ν)))+8*C₂*(A₂*Real.exp (-(c₂/2*M^ν))) := by gcongr
    _ ≤ C₁*(A₁*Real.exp (-(c*M^ν)))+8*C₂*(A₂*Real.exp (-(c*M^ν))) := by
        have := hexp _ (min_le_left _ _)
        have := hexp _ (min_le_right _ _)
        gcongr
    _ = _ := by ring

end TetrominoDeposition.Shells.Costs
