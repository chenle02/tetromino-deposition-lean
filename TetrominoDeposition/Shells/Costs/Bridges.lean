/-
Le Chen. Short connections at one site, for all times and sites of a box. Book, Chapter
16 (P:tt-cost, one box).
-/
module

public import TetrominoDeposition.Shells.Costs.UpperBins

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Costs

open Variables (Scales)

/-- The times of a box, by intervals of length h. -/
lemma time_index {h e s R : ℝ} (hh : 0 < h) (hs : e ≤ s) (hR : s ≤ e+R*h) :
    ∃ i ∈ Finset.range (⌊R⌋₊+1), e+i*h ≤ s ∧ s ≤ e+i*h+h := by
  have h₀ : 0 ≤ (s-e)/h := div_nonneg (sub_nonneg.mpr hs) hh.le
  have h₁ : (s-e)/h ≤ R := (div_le_iff₀ hh).mpr (by linarith only [hR])
  refine ⟨⌊(s-e)/h⌋₊,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor h₁)),?_,?_⟩
  · have := (le_div_iff₀ hh).mp (Nat.floor_le h₀)
    linarith only [this]
  · have := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((s-e)/h))
    linarith only [this]

/-- The bridges. The length is between h and 2h, with h = √M r. -/
lemma bridges {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → Cell.AxisZ} {S : Scales} {v : ℝ → ℝ} (h : Dual.Standing S v) {w : ℝ}
    (hj : ShortJoin P f S.B w) {Q ξ : ℝ} (hQ : 0 < Q) (hξ : 0 < ξ) :
    ∃ C c ν M₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧ 1 ≤ M₀ ∧ ∀ M r e z : ℝ, M₀ ≤ M → S.t₀ ≤ r →
      P.real {ω | ¬ ∀ (a b : Layer) (x : ℤ), IsLayer none a → IsLayer none b →
        e ≤ time a → time a ≤ e+8*M*r → √M*r ≤ time b-time a →
        time b-time a ≤ 2*(√M*r) → |(x:ℝ)-z| ≤ Q*M*S.B r^2 →
        Connected (f ω) w a b x x (ξ*M*S.B r)} ≤ C*Real.exp (-(c*M^ν)) := by
  obtain ⟨C₀,k,hC₀,hk,hp⟩ := hj 4 (by norm_num)
  let ν := 1/(4*k)
  have hν : 0 < ν := by positivity
  have hνk : ν*k = 1/4 := by simp only [ν]; field_simp
  obtain ⟨A,hA,hdec⟩ := Tilted.power_decay (by norm_num : (0:ℝ) < 1/2) hν 2
  refine ⟨9*(2*Q+5)*A*C₀,1/2,ν,max 1 (max (C₀^4) ((C₀/ξ)^2)),by positivity,by norm_num,hν,
    le_max_left _ _,?_⟩
  intro M r e z hM hr
  have hM₁ : 1 ≤ M := (le_max_left _ _).trans hM
  have hM₂ : C₀^4 ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM₃ : (C₀/ξ)^2 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM₀ : 0 < M := by linarith only [hM₁]
  have hr₀ : 0 < r := h.t₀_pos.trans_le hr
  have hr₁ : 1 ≤ r := h.physical.t₀_ge.trans hr
  have hB := h.B_pos hr₀
  set s := √M with hs
  have hs₁ : 1 ≤ s := Real.one_le_sqrt.mpr hM₁
  have hs₀ : 0 < s := by linarith only [hs₁]
  have hss : s*s = M := Real.mul_self_sqrt hM₀.le
  have hsM : s ≤ M := by
    have := mul_le_mul_of_nonneg_left hs₁ hs₀.le
    linarith only [this,hss]
  let l := s*r
  have hl₀ : 0 < l := by positivity
  have hrl : r ≤ l := le_mul_of_one_le_left hr₀.le hs₁
  -- the scale at the length of a bridge
  let q := M^(1/4:ℝ)
  have hq₀ : 0 < q := by positivity
  have hqq : q*q = s := by
    simp only [q]
    rw [hs,Real.sqrt_eq_rpow,← Real.rpow_add hM₀]; norm_num
  have hqs : q = √s := by rw [← hqq,Real.sqrt_mul_self hq₀.le]
  have hBl : S.B l ≤ q*S.B r := by
    have := (div_le_iff₀ hB).mp (h.physical.ratios r l hr hrl).2.2
    rwa [show l/r = s by simp only [l]; field_simp,← hqs] at this
  have hWl : S.B r^2 ≤ S.B l^2 := pow_le_pow_left₀ hB.le (h.B_mono hr₀ hrl) 2
  have hWl₀ : 0 < S.B l^2 := (pow_pos hB 2).trans_le hWl
  have hCq : C₀ ≤ q := by
    have h₁ : (C₀^4)^(1/4:ℝ) ≤ q := Real.rpow_le_rpow (by positivity) hM₂ (by norm_num)
    rwa [← Real.rpow_natCast,← Real.rpow_mul hC₀.le,
      show ((4:ℕ):ℝ)*(1/4) = 1 by norm_num,Real.rpow_one] at h₁
  have hCs : C₀ ≤ ξ*s := by
    have h₁ := Real.sqrt_le_sqrt hM₃
    rw [Real.sqrt_sq (by positivity)] at h₁
    rwa [div_le_iff₀' hξ] at h₁
  let u := M^ν
  have hu : 1 ≤ u := Real.one_le_rpow hM₁ hν.le
  have huk : u^k = q := by
    simp only [u,q]; rw [← Real.rpow_mul hM₀.le,hνk]
  have hcond : C₀*u^k ≤ l := by
    rw [huk]
    calc C₀*q ≤ q*q := mul_le_mul_of_nonneg_right hCq hq₀.le
      _ = s := hqq
      _ ≤ l := le_mul_of_one_le_right hs₀.le hr₁
  have hcost : C₀*S.B l*u^k ≤ ξ*M*S.B r := by
    rw [huk]
    calc C₀*S.B l*q ≤ C₀*(q*S.B r)*q := by gcongr
      _ = C₀*(q*q)*S.B r := by ring
      _ = C₀*s*S.B r := by rw [hqq]
      _ ≤ (ξ*s)*s*S.B r := by gcongr
      _ = ξ*M*S.B r := by rw [← hss]; ring
  -- the cover
  let I := Finset.range (⌊8*s⌋₊+1)
  let J := Finset.Icc (-(⌊Q*M⌋+2)) (⌊Q*M⌋+2)
  let E : ℕ × ℤ → Set Ω := fun i => {ω | ¬ ∀ (a b : Layer) (x y : ℤ),
    IsLayer none a → IsLayer none b → e+i.1*l ≤ time a → time b ≤ e+i.1*l+4*l →
    l/2 ≤ time b-time a → time b-time a ≤ 2*l →
    |(x:ℝ)-(z+i.2*S.B l^2)| ≤ 4*S.B l^2 → |(y:ℝ)-(z+i.2*S.B l^2)| ≤ 4*S.B l^2 →
    Connected (f ω) w a b x y (C₀*S.B l*u^k)}
  have hE : ∀ i ∈ I ×ˢ J, P.real (E i) ≤ C₀*Real.exp (-u) := fun i _ =>
    hp (e+i.1*l) (z+i.2*S.B l^2) u l hu hcond
  have incl : {ω | ¬ ∀ (a b : Layer) (x : ℤ), IsLayer none a → IsLayer none b →
      e ≤ time a → time a ≤ e+8*M*r → s*r ≤ time b-time a →
      time b-time a ≤ 2*(s*r) → |(x:ℝ)-z| ≤ Q*M*S.B r^2 →
      Connected (f ω) w a b x x (ξ*M*S.B r)} ⊆ ⋃ i ∈ I ×ˢ J, E i := by
    intro ω hω
    by_contra hn
    refine hω fun a b x ha hb h₁ h₂ h₃ h₄ hx => ?_
    obtain ⟨i,hi,hi₁,hi₂⟩ := time_index (R := 8*s) hl₀ h₁
      (h₂.trans (le_of_eq (by simp only [l]; rw [← hss]; ring)))
    have hx' : |(x:ℝ)-z| ≤ (Q*M+1)*S.B l^2 := by
      have := mul_le_mul_of_nonneg_left hWl (by positivity : 0 ≤ Q*M)
      linarith only [this,hx,hWl₀]
    obtain ⟨j,hj₁,hj₂⟩ := window_index hWl₀ hx'
    have hmem : (i,j) ∈ I ×ˢ J := Finset.mem_product.mpr ⟨hi,hj₁⟩
    have g := not_not.mp fun hh => hn (mem_biUnion hmem hh)
    have hx₄ : |(x:ℝ)-(z+j*S.B l^2)| ≤ 4*S.B l^2 := by
      rw [← sub_sub]; linarith only [hj₂,hWl₀]
    have h₄' : time b-time a ≤ 2*l := h₄
    have h₃' : l ≤ time b-time a := h₃
    obtain ⟨p,hp₁,hp₂,hp₃,hp₄⟩ := g a b x x ha hb hi₁
      (by linarith only [hi₂,h₄',hl₀]) (by linarith only [h₃',hl₀]) h₄' hx₄ hx₄
    exact ⟨p,hp₁,hp₂,hp₃,hp₄.trans hcost⟩
  have hcard : ((I ×ˢ J).card:ℝ) ≤ 9*(2*Q+5)*M^2 := by
    have hQM : 0 ≤ Q*M := by positivity
    have h₁ : ((I.card:ℕ):ℝ) ≤ 9*M := by
      have := Nat.floor_le (by positivity : 0 ≤ 8*s)
      simp only [I,Finset.card_range]; push_cast
      linarith only [this,hsM,hM₁]
    have h₂ : ((J.card:ℕ):ℝ) ≤ (2*Q+5)*M := by
      have hn : 0 ≤ ⌊Q*M⌋ := Int.floor_nonneg.mpr hQM
      have e₁ : (J.card:ℤ) = 2*⌊Q*M⌋+5 := by
        simp only [J,Int.card_Icc]; omega
      have e₂ : (J.card:ℝ) = 2*(⌊Q*M⌋:ℝ)+5 := by exact_mod_cast e₁
      rw [e₂]
      linarith only [Int.floor_le (Q*M),hM₁]
    rw [Finset.card_product,Nat.cast_mul]
    calc _ ≤ 9*M*((2*Q+5)*M) := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have he : Real.exp (-u) = Real.exp (-(1/2*u))*Real.exp (-(1/2*u)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ P.real (⋃ i ∈ I ×ˢ J, E i) := measureReal_mono incl (measure_ne_top _ _)
    _ ≤ ∑ i ∈ I ×ˢ J, P.real (E i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ I ×ˢ J, C₀*Real.exp (-u) := Finset.sum_le_sum hE
    _ = (I ×ˢ J).card*(C₀*Real.exp (-u)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 9*(2*Q+5)*M^2*(C₀*Real.exp (-u)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 9*(2*Q+5)*C₀*(M^2*Real.exp (-(1/2*u)))*Real.exp (-(1/2*u)) := by rw [he]; ring
    _ ≤ 9*(2*Q+5)*C₀*A*Real.exp (-(1/2*u)) := by
        have := hdec M hM₁
        gcongr
    _ = _ := by ring

end TetrominoDeposition.Shells.Costs
