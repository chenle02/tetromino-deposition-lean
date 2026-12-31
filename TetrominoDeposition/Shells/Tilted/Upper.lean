/-
Le Chen. The upper bound of E:tt-both-costs, for all pairs of sites at once. The long
join is used with at least Y intervals, so short joins are not needed. The error is Y b(t)
instead of a power of log m times b(t). Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Tilted.CoarseScale
public import TetrominoDeposition.Shells.Tilted.Compact
public import TetrominoDeposition.Shells.Tilted.UniformJoin

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Tilted

open Cell (AxisZ)
open Variables (Scales)
open TetrominoDeposition.Shells.Dual

universe u

lemma power_exp {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, 1 ≤ x → x^3*Real.exp (-(c*x^ν)) ≤ A := by
  let k := ⌈3/ν⌉₊
  refine ⟨k.factorial/c^k,by positivity,fun x hx => ?_⟩
  have hx₀ : 0 < x := by linarith
  have h₁ : x^3 ≤ (x^ν)^k := by
    rw [← Real.rpow_natCast x 3,← Real.rpow_natCast (x^ν) k,← Real.rpow_mul hx₀.le]
    refine Real.rpow_le_rpow_of_exponent_le hx ?_
    have := Nat.le_ceil (3/ν)
    rw [div_le_iff₀ hν] at this
    push_cast
    linarith
  have hw : 0 ≤ c*x^ν := by positivity
  have h₂ := Real.pow_div_factorial_le_exp (c*x^ν) hw k
  rw [div_le_iff₀ (by positivity),mul_pow] at h₂
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  have h₃ := mul_le_mul_of_nonneg_right h₁ (pow_pos hc k).le
  linarith

lemma scale_tail {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Y : ℝ) (n : ℕ), 1 ≤ Y →
      (∑ j ∈ Finset.range n, (Y*2^j)^2*Real.exp (-(c*(Y*2^j)^ν))) ≤
        A*Real.exp (-(c/2*Y^ν)) := by
  obtain ⟨A,hA,h⟩ := power_exp (half_pos hc) hν
  refine ⟨2*A,by positivity,fun Y n hY => ?_⟩
  have hY₀ : 0 < Y := by linarith
  have hj : ∀ j : ℕ, (Y*2^j)^2*Real.exp (-(c*(Y*2^j)^ν)) ≤
      A*Real.exp (-(c/2*Y^ν))*(1/2)^j := fun j => by
    have h2 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    set x := Y*2^j with hx
    have hxY : Y ≤ x := le_mul_of_one_le_right hY₀.le h2
    have hx₀ : 0 < x := hY₀.trans_le hxY
    have e₁ : Real.exp (-(c*x^ν)) = Real.exp (-(c/2*x^ν))*Real.exp (-(c/2*x^ν)) := by
      rw [← Real.exp_add]; ring_nf
    have e₂ : Real.exp (-(c/2*x^ν)) ≤ Real.exp (-(c/2*Y^ν)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hY₀.le hxY hν.le) (half_pos hc).le))
    have e₃ : x⁻¹ ≤ (1/2)^j := by
      rw [one_div,inv_pow]
      exact inv_anti₀ (by positivity) (le_mul_of_one_le_left (by positivity) hY)
    calc x^2*Real.exp (-(c*x^ν)) =
          x^3*Real.exp (-(c/2*x^ν))*Real.exp (-(c/2*x^ν))*x⁻¹ := by rw [e₁]; field_simp
      _ ≤ A*Real.exp (-(c/2*Y^ν))*(1/2)^j := by
        gcongr
        exact h x (hY.trans hxY)
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left (sum_geometric_two_le n)
    (by positivity : 0 ≤ A*Real.exp (-(c/2*Y^ν)))
  linarith

variable {S : Scales} {v : ℝ → ℝ}

/-- The largest interval s/2^j whose velocity scale u is at least q. -/
lemma upper_choice (h : Standing S v) (r₁ : ℝ) :
    ∃ q₀ C T : ℝ, 0 < q₀ ∧ 0 < C ∧ S.t₀ ≤ T ∧ r₁ ≤ T ∧ ∀ s, T ≤ s → ∀ q, 0 ≤ q → q ≤ q₀ →
      ∃ j : ℕ, T ≤ s/2^j ∧ q ≤ S.u (s/2^j) ∧ BddAbove (values v q) ∧
        (j = 0 ∨ S.B (s/2^j) ≤ C*(phi v q*(s/2^j))) := by
  have hm := h.one_le_m₀
  have ht := h.t₀_pos
  have hK := h.K_pos
  let T := max (S.t₀*Standing.m₀ S) r₁
  have hT' : S.t₀*Standing.m₀ S ≤ T := le_max_left _ _
  have hT : S.t₀ ≤ T := (le_mul_of_one_le_right ht.le hm).trans hT'
  have hT₀ : 0 < T := ht.trans_le hT
  refine ⟨S.u (2*T),4*Standing.K S,T,h.u_pos (by positivity),by positivity,hT,
    le_max_right _ _,?_⟩
  intro s hs q hq hq₀
  have hex : ∃ j : ℕ, T ≤ s/2^j ∧ q ≤ S.u (s/2^j) := by
    obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div hT₀).mpr hs) (by norm_num : (1:ℝ) < 2)
    have h2 : (0:ℝ) < 2^n := by positivity
    have h₁ : T ≤ s/2^n := (le_div_iff₀' h2).mpr ((le_div_iff₀ hT₀).mp hn)
    refine ⟨n,h₁,hq₀.trans (h.u_anti (hT.trans h₁) ?_)⟩
    rw [div_le_iff₀ h2]
    have := (div_lt_iff₀ hT₀).mp hn'
    rw [pow_succ] at this
    linarith
  classical
  let j := Nat.find hex
  obtain ⟨h₁,h₂⟩ : T ≤ s/2^j ∧ q ≤ S.u (s/2^j) := Nat.find_spec hex
  have hl₀ : 0 < s/2^j := hT₀.trans_le h₁
  have hb := (h.phi_mono hq h₂ (h.comparison_at (hT'.trans h₁)).1).1
  refine ⟨j,h₁,h₂,hb,?_⟩
  rcases Nat.eq_zero_or_eq_succ_pred j with hj|hj
  · exact .inl hj
  right
  have hmin := Nat.find_min hex (Nat.pred_lt_self (show 0 < j by omega))
  have he : s/2^(j.pred) = 2*(s/2^j) := by
    conv_rhs => rw [hj,Nat.succ_eq_add_one,pow_succ]
    field_simp
  change ¬(T ≤ s/2^(j.pred) ∧ q ≤ S.u (s/2^(j.pred))) at hmin
  rw [he] at hmin
  set l := s/2^j
  have h₃ : S.u (2*l) ≤ q := by
    by_contra hn
    exact hmin ⟨by linarith,(not_le.mp hn).le⟩
  have h₄ := (h.comparison_at (by linarith : S.t₀*Standing.m₀ S ≤ 2*l)).2.1
  have h₅ := h₄.trans (h.phi_mono (h.u_pos (by positivity)).le h₃ hb).2
  rw [div_le_iff₀ (by positivity)] at h₅
  calc S.B l ≤ S.B (2*l) := h.B_mono hl₀ (by linarith)
    _ ≤ phi v q*(2*Standing.K S*(2*l)) := h₅
    _ = _ := by ring

lemma floor_near {W x : ℝ} (hW : 0 < W) : |x-⌊x/W⌋*W| ≤ W := by
  have h₁ := (le_div_iff₀ hW).mp (Int.floor_le (x/W))
  have h₂ := (div_lt_iff₀ hW).mp (Int.lt_floor_add_one (x/W))
  rw [abs_le]
  constructor <;> linarith

lemma floor_apart {W x y M : ℝ} (hW : 0 < W) (hM : 1 ≤ M) (h : |y-x| ≤ M*W) :
    ⌊y/W⌋-⌊x/W⌋ ∈ Finset.Icc (-⌊3*M⌋) ⌊3*M⌋ := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have h₃ : y/W-x/W ≤ M := by rw [← sub_div,div_le_iff₀ hW]; exact h₂
  have h₄ : -M ≤ y/W-x/W := by rw [← sub_div,le_div_iff₀ hW]; linarith
  have a₁ := Int.floor_le (x/W)
  have a₂ := Int.lt_floor_add_one (x/W)
  have b₁ := Int.floor_le (y/W)
  have b₂ := Int.lt_floor_add_one (y/W)
  rw [Finset.mem_Icc]
  constructor
  · rw [neg_le,Int.le_floor]
    push_cast
    linarith
  · rw [Int.le_floor]
    push_cast
    linarith

/-- The upper bound of E:tt-both-costs on an interval of duration t, for all starts in a
window of width L W_t and all ends at a small velocity. -/
lemma upper (hS : Standing S v) {C₁ c₁ ν r₁ : ℝ} (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hν : 0 < ν) :
    ∃ q₀ C c T : ℝ, 0 < q₀ ∧ 0 < C ∧ 0 < c ∧ S.t₀ ≤ T ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {f : Ω → AxisZ}, LongJoinWith 3 C₁ c₁ ν r₁ P f S.B (v 0) →
      ∀ t e z L Y : ℝ, 1 ≤ L → 1 ≤ Y → T*Y ≤ t →
        P.real {ω | ¬ ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
          time a = e → time b = e+t → |(x:ℝ)-z| ≤ L*S.W t → |(y:ℝ)-x| ≤ q₀*t →
            Connected (f ω) (v 0) a b x y
              (C*(t*phi v (|(y:ℝ)-x|/t)) + C*S.B t*Y)} ≤
          C*L*Real.exp (-(c*Y^ν)) := by
  obtain ⟨q₀,C',T,hq₀,hC',hT,hT₁,hj⟩ := upper_choice hS r₁
  obtain ⟨A,hA,htail⟩ := scale_tail hc₁ hν
  have hP := hS.physical
  have hT₀ : 0 < T := hP.t₀_pos.trans_le hT
  let C := max (max (C₁*C') C₁) (28*C₁*A)
  have hC : 0 < C := lt_max_of_lt_left (lt_max_of_lt_right hC₁)
  have hCa : C₁*C' ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCb : C₁ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨q₀,C,c₁/2,T,hq₀,hC,half_pos hc₁,hT,?_⟩
  intro Ω _ P _ f hjoin t e z L Y hL hY ht
  have hY₀ : 0 < Y := by linarith
  have ht₀ : 0 < t := (mul_pos hT₀ hY₀).trans_le ht
  have hs : T ≤ t/Y := (le_div_iff₀ hY₀).mpr ht
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (t/Y/T) (by norm_num : (1:ℝ) < 2)
  let l : ℕ → ℝ := fun j => t/Y/2^j
  let m : ℕ → ℝ := fun j => Y*2^j
  have hml : ∀ j, m j*l j = t := fun j => by simp only [m,l]; field_simp
  have hm : ∀ j, 1 ≤ m j := fun j =>
    one_le_mul_of_one_le_of_one_le hY (one_le_pow₀ (by norm_num))
  let I : ℕ → Finset (ℤ × ℤ) := fun j =>
    nearBins z (L*S.W t) (S.W (l j)) ×ˢ Finset.Icc (-⌊3*m j⌋) ⌊3*m j⌋
  let F : ℕ → ℤ × ℤ → Set Ω := fun j i => {ω | ¬ ∀ (a b : Layer) (x y : ℤ),
    IsLayer none a → IsLayer none b → time a = e → time b = e+m j*l j →
    |(x:ℝ)-i.1*S.W (l j)| ≤ S.B (l j)^2 → |(y:ℝ)-(i.1+i.2)*S.W (l j)| ≤ S.B (l j)^2 →
    Connected (f ω) (v 0) a b x y (C₁*m j*S.B (l j))}
  let E : ℕ → Set Ω := fun j => {ω | T ≤ l j ∧ ω ∈ ⋃ i ∈ I j, F j i}
  have hE : ∀ j, P.real (E j) ≤ 28*C₁*L*((Y*2^j)^2*Real.exp (-(c₁*(Y*2^j)^ν))) := by
    intro j
    by_cases hr : T ≤ l j
    · have hl₀ : 0 < l j := hT₀.trans_le hr
      have hW := hP.W_pos hl₀
      have hm₀ : 0 < m j := zero_lt_one.trans_le (hm j)
      have hlt : l j ≤ t := by
        rw [← hml j]
        exact le_mul_of_one_le_left hl₀.le (hm j)
      have h₁ : S.W t ≤ m j*S.W (l j) := by
        have := hP.upperWidth (hT.trans hr) hlt
        rwa [show t/l j = m j by rw [div_eq_iff hl₀.ne',hml j]] at this
      have hF : ∀ i ∈ I j, P.real (F j i) ≤ C₁*Real.exp (-(c₁*(m j)^ν)) := by
        intro i hi
        refine hjoin e (l j) (m j) _ _ (hT₁.trans hr) (hm j) ?_
        have hk := Finset.mem_Icc.mp (Finset.mem_product.mp hi).2
        have hf := Int.floor_le (3*m j)
        have hk₁ : (i.2:ℝ) ≤ 3*m j := (Int.cast_le.mpr hk.2).trans hf
        have hk₂ : -(3*m j) ≤ (i.2:ℝ) := by
          have : ((-⌊3*m j⌋:ℤ):ℝ) ≤ i.2 := Int.cast_le.mpr hk.1
          push_cast at this
          linarith
        have e₁ : (i.1:ℝ)*S.W (l j)-(i.1+i.2)*S.W (l j) = -(i.2*S.W (l j)) := by ring
        rw [e₁,abs_neg,abs_mul,abs_of_pos hW]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hk₂,hk₁⟩) hW.le
      have hcard : ((I j).card:ℝ) ≤ 28*L*(m j)^2 := by
        rw [Finset.card_product,Nat.cast_mul]
        have h₂ : L*S.W t/S.W (l j) ≤ L*m j := by
          rw [div_le_iff₀ hW,mul_assoc]
          exact mul_le_mul_of_nonneg_left h₁ (by linarith)
        have h₃ : 1 ≤ L*m j := one_le_mul_of_one_le_of_one_le hL (hm j)
        have h₄ : ((nearBins z (L*S.W t) (S.W (l j))).card:ℝ) ≤ 4*(L*m j) :=
          (near_card hW (mul_nonneg (by linarith) (hP.W_pos ht₀).le)).trans (by linarith)
        have h₅ : ((Finset.Icc (-⌊3*m j⌋) ⌊3*m j⌋).card:ℝ) ≤ 7*m j := by
          have hf₀ : 0 ≤ ⌊3*m j⌋ := Int.floor_nonneg.mpr (by linarith)
          have e₁ : ((Finset.Icc (-⌊3*m j⌋) ⌊3*m j⌋).card:ℤ) = ⌊3*m j⌋+1-(-⌊3*m j⌋) :=
            Int.card_Icc_of_le _ _ (by omega)
          have e₂ : ((Finset.Icc (-⌊3*m j⌋) ⌊3*m j⌋).card:ℝ) =
              (⌊3*m j⌋:ℝ)+1-(-⌊3*m j⌋) := by exact_mod_cast e₁
          have := Int.floor_le (3*m j)
          have := hm j
          linarith
        calc _ ≤ 4*(L*m j)*(7*m j) := mul_le_mul h₄ h₅ (by positivity) (by positivity)
          _ = _ := by ring
      calc P.real (E j) ≤ P.real (⋃ i ∈ I j, F j i) :=
          measureReal_mono (fun ω h => h.2) (measure_ne_top _ _)
        _ ≤ ∑ i ∈ I j, P.real (F j i) := measureReal_biUnion_finset_le _ _
        _ ≤ (I j).card*(C₁*Real.exp (-(c₁*(m j)^ν))) := by
          rw [← nsmul_eq_mul]
          exact Finset.sum_le_card_nsmul _ _ _ hF
        _ ≤ 28*L*(m j)^2*(C₁*Real.exp (-(c₁*(m j)^ν))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by simp only [m]; ring
    · have : E j = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hr hω.1
      rw [this,measureReal_empty]
      positivity
  have hsum : P.real (⋃ j ∈ Finset.range n, E j) ≤ C*L*Real.exp (-(c₁/2*Y^ν)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j _ => hE j).trans ?_)
    rw [← Finset.mul_sum]
    calc _ ≤ 28*C₁*L*(A*Real.exp (-(c₁/2*Y^ν))) :=
          mul_le_mul_of_nonneg_left (htail Y n hY) (by positivity)
      _ = 28*C₁*A*(L*Real.exp (-(c₁/2*Y^ν))) := by ring
      _ ≤ C*(L*Real.exp (-(c₁/2*Y^ν))) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by ring
  refine (measureReal_mono (fun ω hbad => ?_) (measure_ne_top _ _)).trans hsum
  by_contra hgood
  refine hbad fun a b x y ha hb hta htb hx hd => ?_
  have hq : 0 ≤ |(y:ℝ)-x|/t := by positivity
  obtain ⟨j,hr,hu,hbdd,hcase⟩ := hj (t/Y) hs _ hq ((div_le_iff₀ ht₀).mpr hd)
  change T ≤ l j at hr
  change |(y:ℝ)-x|/t ≤ S.u (l j) at hu
  change j = 0 ∨ S.B (l j) ≤ C'*(phi v (|(y:ℝ)-x|/t)*l j) at hcase
  have hl₀ : 0 < l j := hT₀.trans_le hr
  have hW := hP.W_pos hl₀
  have hm₀ : 0 < m j := zero_lt_one.trans_le (hm j)
  have hjn : j < n := by
    by_contra hnj
    have h₁ : (2:ℝ)^n ≤ 2^j := pow_le_pow_right₀ (by norm_num) (not_lt.mp hnj)
    have h₂ : T*2^j ≤ t/Y := (le_div_iff₀ (by positivity)).mp hr
    have h₃ := (div_lt_iff₀ hT₀).mp hn
    nlinarith
  have hyx : |(y:ℝ)-x| ≤ m j*S.W (l j) := by
    have h₁ := (div_le_iff₀ ht₀).mp hu
    rw [Standing.W_eq_mul hl₀]
    calc _ ≤ S.u (l j)*t := h₁
      _ = m j*(l j*S.u (l j)) := by rw [← hml j]; ring
  have hmem : (⌊(x:ℝ)/S.W (l j)⌋,⌊(y:ℝ)/S.W (l j)⌋-⌊(x:ℝ)/S.W (l j)⌋) ∈ I j :=
    Finset.mem_product.mpr ⟨near_mem hW hx,floor_apart hW (hm j) hyx⟩
  have hnot : ω ∉ F j (⌊(x:ℝ)/S.W (l j)⌋,⌊(y:ℝ)/S.W (l j)⌋-⌊(x:ℝ)/S.W (l j)⌋) := fun h =>
    hgood (mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hjn))
      ⟨hr,mem_biUnion (Finset.mem_coe.mpr hmem) h⟩)
  obtain ⟨p,hp₁,hp₂,hp₃,hp₄⟩ := not_not.mp hnot a b x y ha hb hta (by rw [htb,hml j])
    (floor_near hW) (by
      push_cast
      rw [add_sub_cancel]
      exact floor_near hW)
  refine ⟨p,hp₁,hp₂,hp₃,hp₄.trans ?_⟩
  have hφ := phi_nonneg hbdd
  have hB := hP.pos t ht₀
  have hBl := (hP.pos _ hl₀).le
  rcases hcase with rfl|hcase
  · have h₁ : m 0 = Y := by simp [m]
    have h₂ : S.B (l 0) ≤ S.B t := hS.B_mono hl₀ (by
      rw [← hml 0]; exact le_mul_of_one_le_left hl₀.le (hm 0))
    have h₃ : 0 ≤ C*(t*phi v (|(y:ℝ)-x|/t)) := by positivity
    rw [h₁]
    calc C₁*Y*S.B (l 0) ≤ C*Y*S.B t := by gcongr
      _ = C*S.B t*Y := by ring
      _ ≤ _ := le_add_of_nonneg_left h₃
  · have h₃ : 0 ≤ C*S.B t*Y := by positivity
    calc C₁*m j*S.B (l j) ≤ C₁*m j*(C'*(phi v (|(y:ℝ)-x|/t)*l j)) := by gcongr
      _ = C₁*C'*(m j*l j*phi v (|(y:ℝ)-x|/t)) := by ring
      _ = C₁*C'*(t*phi v (|(y:ℝ)-x|/t)) := by rw [hml j]
      _ ≤ C*(t*phi v (|(y:ℝ)-x|/t)) := mul_le_mul_of_nonneg_right hCa (by positivity)
      _ ≤ _ := le_add_of_nonneg_right h₃

end TetrominoDeposition.Shells.Tilted
