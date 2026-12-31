/-
Le Chen. The upper cost bound for all times and sites of one box. Book, Chapter 16
(E:tt-band, upper half).
-/
module

public import TetrominoDeposition.Shells.Costs.BandLower

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Costs

open Graphical (Counts)
open Variables (Scales)

universe u

lemma cover_card {R : ℝ} (hR : 0 ≤ R) :
    ((Finset.Icc (-(⌊R⌋+2)) (⌊R⌋+2)).card:ℝ) ≤ 2*R+5 := by
  have hn : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr hR
  have e₁ : ((Finset.Icc (-(⌊R⌋+2)) (⌊R⌋+2)).card:ℤ) = 2*⌊R⌋+5 := by
    rw [Int.card_Icc]; omega
  have e₂ : ((Finset.Icc (-(⌊R⌋+2)) (⌊R⌋+2)).card:ℝ) = 2*(⌊R⌋:ℝ)+5 := by exact_mod_cast e₁
  rw [e₂]
  linarith only [Int.floor_le R]

theorem band_upper (shift : AxisShift.{u}) (joins : Ring.Joins.{u}) {α : unitInterval}
    (hα : 0 < (α:ℝ)) {S : Scales} {v : ℝ → ℝ} (h : Dual.Standing S v)
    (hv : Cell.CommonVelocityOn.{u} α v) (hF : Cell.FixedTailBounds.{u} α v S.B)
    (hML : Tilted.MeanLimit.{u} α S v) (hdir : Ring.Join.Directions.{u} α (v 0) S.B)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Cell.Bits} (hm : MarkedClocks α P N B)
    (hj : ShortJoin (P.prod P) (Prod.map (Cell.stored N B) (Cell.stored N B)) S.B (v 0))
    {Q ξ : ℝ} (hQ : 0 < Q) (hξ : 0 < ξ) :
    ∃ C c ν M₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧ 1 ≤ M₀ ∧ S.t₀ ≤ r₀ ∧
      ∀ M r e z : ℝ, M₀ ≤ M → r₀ ≤ r →
        (P.prod P).real {w | ¬ ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
          e ≤ time a → time a ≤ e+M*r → M*r ≤ time b-time a → time b-time a ≤ 2*(M*r) →
          |(x:ℝ)-z| ≤ Q*M*S.B r^2 → |(y:ℝ)-x| ≤ Q*M*S.B r^2 →
          Connected (Prod.map (Cell.stored N B) (Cell.stored N B) w) (v 0) a b x y
            ((time b-time a)*Dual.phi v (((y:ℝ)-x)/(time b-time a))+ξ*M*S.B r)} ≤
              C*Real.exp (-(c*M^ν)) := by
  classical
  obtain ⟨C₁,c₁,ν₁,M₁,hC₁,hc₁,hν₁,hM₁,hbr⟩ := bridges h hj (Q := 2*Q) (ξ := ξ/8)
    (by positivity) (by positivity)
  obtain ⟨C₂,c₂,ν₂,K₀,r₁,hC₂,hc₂,hν₂,hK₀,hr₁,hup⟩ := upper_bins shift joins hα h hv hF hML hdir
    (D := 2*(Q+2)) (ξ := ξ/8) (by positivity) (by positivity)
  obtain ⟨G,r₂,hG,hr₂,hdur⟩ := duration_cost h (Q := 2*Q) (ξ := ξ/8) (by positivity)
    (by positivity)
  let ν := min ν₁ ν₂
  have hν : 0 < ν := lt_min hν₁ hν₂
  let c₃ := c₂*(1/2:ℝ)^ν₂
  have hc₃ : 0 < c₃ := by positivity
  obtain ⟨A₁,hA₁,ha₁⟩ := absorb hc₁ hν (min_le_left ν₁ ν₂) 0
  obtain ⟨A₂,hA₂,ha₂⟩ := absorb hc₃ hν (min_le_right ν₁ ν₂) 3
  let c := min (c₁/2) (c₃/2)
  have hc : 0 < c := by positivity
  let H := 8*(2*Q+5)*(4*Q+5)
  have hH : 0 < H := by positivity
  refine ⟨C₁*A₁+H*C₂*A₂,c,ν,max M₁ (max (max 64 (2*K₀)) ((16*G/ξ)^2)),max r₁ r₂,
    by positivity,hc,hν,hM₁.trans (le_max_left _ _),hr₁.trans (le_max_left _ _),?_⟩
  intro M r e z hM hr
  have hMM₁ : M₁ ≤ M := (le_max_left _ _).trans hM
  have hM₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM64 : 64 ≤ M := (le_max_left _ _).trans hM₂
  have hMK : 2*K₀ ≤ M := (le_max_right _ _).trans hM₂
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
  have hs₈ : 8 ≤ s := by
    have := Real.sqrt_le_sqrt hM64
    rwa [show (64:ℝ) = 8^2 by norm_num,Real.sqrt_sq (by norm_num)] at this
  have hs₀ : 0 < s := by linarith only [hs₁]
  have hss : s*s = M := Real.mul_self_sqrt hM₀.le
  have hs₈M : 8*s ≤ M := by
    have := mul_le_mul_of_nonneg_right hs₈ hs₀.le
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
  have hlM : 8*l ≤ M*r := by
    have := mul_le_mul_of_nonneg_right hs₈M hr₀.le
    simp only [l]; linarith only [this]
  have hsl : s*l = M*r := by simp only [l]; rw [← mul_assoc,hss]
  -- the grid
  let κ : ℕ × ℕ → ℝ := fun i => ((i.2:ℝ)-i.1-3)*s
  let J := Finset.Icc (-(⌊Q*M⌋+2)) (⌊Q*M⌋+2)
  let J' := Finset.Icc (-(⌊2*Q*M⌋+2)) (⌊2*Q*M⌋+2)
  let good : (ℕ × ℕ) × (ℤ × ℤ) → Prop := fun i => M/2 ≤ κ i.1 ∧
    |(z+i.2.1*S.B r^2)-(z+i.2.2*S.B r^2)| ≤ 2*(Q+2)*κ i.1*S.B r^2
  let I₀ := (Finset.range (⌊s⌋₊+1) ×ˢ Finset.range (⌊3*s⌋₊+1)) ×ˢ (J ×ˢ J')
  let I := I₀.filter good
  let f := Prod.map (Cell.stored N B) (Cell.stored N B)
  let E₀ : Set (Ω × Ω) := {w | ¬ ∀ (a b : Layer) (x : ℤ), IsLayer none a → IsLayer none b →
    e ≤ time a → time a ≤ e+8*M*r → √M*r ≤ time b-time a →
    time b-time a ≤ 2*(√M*r) → |(x:ℝ)-z| ≤ 2*Q*M*S.B r^2 →
    Connected (f w) (v 0) a b x x (ξ/8*M*S.B r)}
  let E : (ℕ × ℕ) × (ℤ × ℤ) → Set (Ω × Ω) := fun i => {w | ¬ ∀ (a b : Layer) (x y : ℤ),
    IsLayer none a → IsLayer none b → time a = e+i.1.1*l+2*l →
    time b = e+i.1.1*l+2*l+κ i.1*r →
    |(x:ℝ)-(z+i.2.1*S.B r^2)| ≤ S.B r^2 → |(y:ℝ)-(z+i.2.2*S.B r^2)| ≤ S.B r^2 →
    Connected (f w) (v 0) a b x y
      (κ i.1*r*Dual.phi v (((y:ℝ)-x)/(κ i.1*r))+ξ/8*κ i.1*S.B r)}
  have q₀ : (P.prod P).real E₀ ≤ C₁*Real.exp (-(c₁*M^ν₁)) := hbr M r e z hMM₁ hrt
  have q₁ : ∀ i ∈ I, (P.prod P).real (E i) ≤ C₂*Real.exp (-(c₃*M^ν₂)) := by
    intro i hi
    obtain ⟨hκ,hz⟩ := (Finset.mem_filter.mp hi).2
    refine (hup Ω P N B hm (κ i.1) r (e+i.1.1*l+2*l) _ _
      (by linarith only [hκ,hMK]) hr₁' hz).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hC₂.le
    calc c₃*M^ν₂ = c₂*(1/2*M)^ν₂ := by
          rw [Real.mul_rpow (by norm_num) hM₀.le]; simp only [c₃]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (by linarith only [hκ]) hν₂.le) hc₂.le
  have incl : {w | ¬ ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
      e ≤ time a → time a ≤ e+M*r → M*r ≤ time b-time a → time b-time a ≤ 2*(M*r) →
      |(x:ℝ)-z| ≤ Q*M*S.B r^2 → |(y:ℝ)-x| ≤ Q*M*S.B r^2 →
      Connected (f w) (v 0) a b x y
        ((time b-time a)*Dual.phi v (((y:ℝ)-x)/(time b-time a))+ξ*M*S.B r)} ⊆
      E₀ ∪ ⋃ i ∈ I, E i := by
    intro w hw
    by_contra hn
    rw [mem_union,not_or] at hn
    obtain ⟨g₀,g₁⟩ := hn
    have g₀ := not_not.mp g₀
    refine hw fun a b x y ha hb t₁ t₂ t₃ t₄ hx hd => ?_
    have hMr := mul_pos hM₀ hr₀
    obtain ⟨i,hi,hi₁,hi₂⟩ := time_index (R := s) hl₀ t₁ (by rw [hsl]; exact t₂)
    obtain ⟨j,hj,hj₁,hj₂⟩ := time_index (h := l) (e := e) (s := time b) (R := 3*s) hl₀
      (by linarith only [t₁,t₃,hMr]) (by rw [mul_assoc,hsl]; linarith only [t₂,t₄])
    have eκ : κ (i,j)*r = (e+j*l-l)-(e+i*l+2*l) := by simp only [κ,l]; ring
    have hκ₁ : (time b-time a)-4*l ≤ κ (i,j)*r := by
      rw [eκ]; linarith only [hi₁,hj₂]
    have hκ₂ : κ (i,j)*r ≤ (time b-time a)-2*l := by
      rw [eκ]; linarith only [hi₂,hj₁]
    have hκM : M/2 ≤ κ (i,j) :=
      le_of_mul_le_mul_right (by linarith only [hκ₁,t₃,hlM]) hr₀
    have hκ₃ : κ (i,j) ≤ 2*M :=
      le_of_mul_le_mul_right (by linarith only [hκ₂,t₄,hl₀]) hr₀
    have hκ₀ : 0 < κ (i,j) := by linarith only [hκM,hM₀]
    have hMW : 0 ≤ Q*M*S.B r^2 := by positivity
    have hy : |(y:ℝ)-z| ≤ 2*Q*M*S.B r^2 := by
      have e₁ : (y:ℝ)-z = (y-x)+(x-z) := by ring
      rw [e₁]
      exact (abs_add_le _ _).trans (by linarith only [hx,hd])
    obtain ⟨k,hk₁,hk₂⟩ := window_index (R := Q*M) hW (by linarith only [hx,hW])
    obtain ⟨k',hk₁',hk₂'⟩ := window_index (R := 2*Q*M) hW (by linarith only [hy,hW])
    rw [sub_sub] at hk₂ hk₂'
    have hgood : good ((i,j),(k,k')) := by
      refine ⟨hκM,?_⟩
      change |(z+k*S.B r^2)-(z+k'*S.B r^2)| ≤ 2*(Q+2)*κ (i,j)*S.B r^2
      have e₁ : (z+k*S.B r^2)-(z+k'*S.B r^2) =
          ((y:ℝ)-(z+k'*S.B r^2))-((x:ℝ)-(z+k*S.B r^2))-((y:ℝ)-x) := by ring
      rw [e₁]
      have h₁ := abs_sub ((y:ℝ)-(z+k'*S.B r^2)-((x:ℝ)-(z+k*S.B r^2))) ((y:ℝ)-x)
      have h₂ := abs_sub ((y:ℝ)-(z+k'*S.B r^2)) ((x:ℝ)-(z+k*S.B r^2))
      have h₃ : (Q+2)*M*S.B r^2 ≤ 2*(Q+2)*κ (i,j)*S.B r^2 := by
        refine mul_le_mul_of_nonneg_right ?_ hW.le
        have := mul_le_mul_of_nonneg_left hκM (by positivity : 0 ≤ 2*(Q+2))
        linarith only [this]
      have h₄ : S.B r^2 ≤ M*S.B r^2 := le_mul_of_one_le_left hW.le hM1
      linarith only [h₁,h₂,h₃,h₄,hk₂,hk₂',hd]
    have hmem : ((i,j),(k,k')) ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hi,hj⟩,Finset.mem_product.mpr ⟨hk₁,hk₁'⟩⟩,hgood⟩
    have g₁ := not_not.mp fun hh => g₁ (mem_biUnion hmem hh)
    have hi₀ : 0 ≤ (i:ℝ)*l := by positivity
    have hl' : √M*r = l := rfl
    have hκr : 0 < κ (i,j)*r := mul_pos hκ₀ hr₀
    have b₁ := g₀ a (before (e+i*l+2*l)) x ha (.inl rfl) t₁
      (by linarith only [t₂,hMr])
      (by rw [hl']; change l ≤ e+i*l+2*l-time a; linarith only [hi₂])
      (by rw [hl']; change e+i*l+2*l-time a ≤ 2*l; linarith only [hi₁])
      (by linarith only [hx,hMW])
    have b₂ := g₀ (before (e+j*l-l)) b y (.inl rfl) hb
      (by change e ≤ e+j*l-l; linarith only [eκ,hκr,hi₀,hl₀])
      (by change e+j*l-l ≤ e+8*M*r; linarith only [hj₁,t₂,t₄,hl₀,hMr])
      (by rw [hl']; change l ≤ time b-(e+j*l-l); linarith only [hj₁])
      (by rw [hl']; change time b-(e+j*l-l) ≤ 2*l; linarith only [hj₂]) hy
    have b₃ := g₁ (before (e+i*l+2*l)) (before (e+j*l-l)) x y (.inl rfl) (.inl rfl) rfl
      (by change e+j*l-l = e+i*l+2*l+κ (i,j)*r; rw [eκ]; ring) hk₂ hk₂'
    obtain ⟨o,ho,ho₁,ho₂,ho₃⟩ := connected_join (connected_join b₁ b₃) b₂
    refine ⟨o,ho,ho₁,ho₂,ho₃.trans ?_⟩
    -- the change of duration
    have ht : 0 < time b-time a := hMr.trans_le t₃
    have vel : ∀ t : ℝ, M*r ≤ 2*t → |((y:ℝ)-x)/t| ≤ 2*Q*S.u r := by
      intro t htM
      have ht' : 0 < t := by linarith only [htM,hMr]
      rw [abs_div,abs_of_pos ht',div_le_iff₀ ht',Dual.u_eq]
      calc _ ≤ Q*M*S.B r^2 := hd
        _ = Q*(S.B r^2/r)*(M*r) := by field_simp
        _ ≤ Q*(S.B r^2/r)*(2*t) := by gcongr
        _ = _ := by ring
    have hu := hdur r (κ (i,j)*r) (time b-time a) ((y:ℝ)-x) hr₂' hκr ht
      (vel _ (by linarith only [hκ₁,t₃,hlM])) (vel _ (by linarith only [t₃,ht]))
    have hab : |(time b-time a)-κ (i,j)*r| ≤ 4*l :=
      abs_le.mpr ⟨by linarith only [hκ₂,hl₀],by linarith only [hκ₁]⟩
    have hκr₂ : κ (i,j)*r ≤ 2*M*r := mul_le_mul_of_nonneg_right hκ₃ hr₀.le
    have herr : (ξ/8*(κ (i,j)*r)+G*|(time b-time a)-κ (i,j)*r|)/r*S.B r ≤
        ξ/2*M*S.B r := by
      refine mul_le_mul_of_nonneg_right ?_ hB.le
      rw [div_le_iff₀ hr₀]
      have h₁ := mul_le_mul_of_nonneg_left hab hG.le
      have h₂ := mul_le_mul_of_nonneg_left hκr₂ (by positivity : 0 ≤ ξ/8)
      have h₃ := mul_le_mul_of_nonneg_right hsG hr₀.le
      have h₄ : G*(4*l) = 4*G*s*r := by simp only [l]; ring
      linarith only [h₁,h₂,h₃,h₄]
    have hκB : ξ/8*κ (i,j)*S.B r ≤ ξ/4*M*S.B r := by
      refine mul_le_mul_of_nonneg_right ?_ hB.le
      have := mul_le_mul_of_nonneg_left hκ₃ (by positivity : 0 ≤ ξ/8)
      linarith only [this]
    change ξ/8*M*S.B r+(κ (i,j)*r*Dual.phi v (((y:ℝ)-x)/(κ (i,j)*r))+ξ/8*κ (i,j)*S.B r)+
      ξ/8*M*S.B r ≤ _
    linarith only [hu,herr,hκB]
  have hcard : (I.card:ℝ) ≤ H*M^3 := by
    have h₀ : (I.card:ℝ) ≤ (((⌊s⌋₊+1)*(⌊3*s⌋₊+1)*(J.card*J'.card):ℕ):ℝ) := by
      have := Finset.card_filter_le I₀ good
      simp only [I₀,Finset.card_product,Finset.card_range] at this
      exact_mod_cast this
    refine h₀.trans ?_
    push_cast
    have h₂ := Nat.floor_le hs₀.le
    have h₃ := Nat.floor_le (by positivity : 0 ≤ 3*s)
    have h₄ : (J.card:ℝ) ≤ (2*Q+5)*M :=
      (cover_card (by positivity)).trans (by linarith only [hM1])
    have h₅ : (J'.card:ℝ) ≤ (4*Q+5)*M :=
      (cover_card (by positivity)).trans (by linarith only [hM1])
    calc _ ≤ (2*s)*(4*s)*(((2*Q+5)*M)*((4*Q+5)*M)) := by
          have : (⌊s⌋₊:ℝ)+1 ≤ 2*s := by linarith only [h₂,hs₁]
          have : (⌊3*s⌋₊:ℝ)+1 ≤ 4*s := by linarith only [h₃,hs₁]
          gcongr
      _ = 8*(s*s)*((2*Q+5)*(4*Q+5)*M^2) := by ring
      _ = H*M^3 := by rw [hss]; simp only [H]; ring
  have hexp : ∀ c' : ℝ, c ≤ c' → Real.exp (-(c'*M^ν)) ≤ Real.exp (-(c*M^ν)) := by
    intro c' hc'
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg hM₀.le _)
  have f₁ := ha₁ M hM1
  have f₂ := ha₂ M hM1
  rw [pow_zero,one_mul] at f₁
  calc _ ≤ (P.prod P).real (E₀ ∪ ⋃ i ∈ I, E i) := measureReal_mono incl (measure_ne_top _ _)
    _ ≤ (P.prod P).real E₀+∑ i ∈ I, (P.prod P).real (E i) :=
        (measureReal_union_le _ _).trans
          (add_le_add le_rfl (measureReal_biUnion_finset_le _ _))
    _ ≤ C₁*Real.exp (-(c₁*M^ν₁))+∑ _i ∈ I, C₂*Real.exp (-(c₃*M^ν₂)) :=
        add_le_add q₀ (Finset.sum_le_sum q₁)
    _ = C₁*Real.exp (-(c₁*M^ν₁))+I.card*(C₂*Real.exp (-(c₃*M^ν₂))) := by
        rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ C₁*Real.exp (-(c₁*M^ν₁))+H*M^3*(C₂*Real.exp (-(c₃*M^ν₂))) := by gcongr
    _ = C₁*Real.exp (-(c₁*M^ν₁))+H*C₂*(M^3*Real.exp (-(c₃*M^ν₂))) := by ring
    _ ≤ C₁*(A₁*Real.exp (-(c₁/2*M^ν)))+H*C₂*(A₂*Real.exp (-(c₃/2*M^ν))) := by gcongr
    _ ≤ C₁*(A₁*Real.exp (-(c*M^ν)))+H*C₂*(A₂*Real.exp (-(c*M^ν))) := by
        have := hexp _ (min_le_left _ _)
        have := hexp _ (min_le_right _ _)
        gcongr
    _ = _ := by ring

end TetrominoDeposition.Shells.Costs
