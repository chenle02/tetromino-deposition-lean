/-
Le Chen. A short part of an optimal path costs a fixed fraction of a longer part.
Deterministic. Book, Chapter 16 (E:tt-contraction).
-/
module

public import TetrominoDeposition.Shells.Dual.Estimates

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Tilted

open Variables (Scales kappa)
open TetrominoDeposition.Shells.Dual

variable {S : Scales} {v : ℝ → ℝ}

/-- A_J of the proof. An empty interval gives zero. -/
def part (v : ℝ → ℝ) (x d : ℝ) : ℝ := x*phi v (|d|/x)

lemma phi_at_zero (h : Standing S v) : phi v 0 = 0 := by
  have hv : ∀ p, p*0-kappa v p ≤ 0 := fun p => by
    rw [mul_zero,zero_sub]
    exact neg_nonpos.mpr (h.kappa_nonneg p)
  exact le_antisymm (phi_le hv) (phi_nonneg (bddAbove_values hv))

/-- Convexity at zero. -/
lemma phi_scale (h : Standing S v) {q s : ℝ} (hb : BddAbove (values v q)) (hs : 0 ≤ s)
    (hs' : s ≤ 1) : phi v (s*q) ≤ s*phi v q := by
  refine phi_le fun p => ?_
  have h₁ := mul_le_mul_of_nonneg_left (value_le_phi hb p) hs
  have h₂ : s*kappa v p ≤ kappa v p := mul_le_of_le_one_left (h.kappa_nonneg p) hs'
  linarith

/-- One of three displacements carries a third of the sum. -/
lemma one_third (a b c : ℝ) :
    |a+b+c| ≤ 3*|a| ∨ |a+b+c| ≤ 3*|b| ∨ |a+b+c| ≤ 3*|c| := by
  by_contra hn
  push Not at hn
  have := abs_add_three a b c
  linarith [hn.1,hn.2.1,hn.2.2]

/-- The cost scale of a whole against its short part and the two other parts. -/
lemma three_parts (h : Standing S v) :
    ∃ q₀ C : ℝ, 0 < q₀ ∧ 1 ≤ C ∧
      (∀ x d : ℝ, 0 ≤ x → |d| ≤ q₀*x → 0 ≤ part v x d) ∧
      ∀ x y z a b c : ℝ, 0 < x → 0 ≤ y → 0 ≤ z → |a| ≤ q₀*x → |b| ≤ q₀*y → |c| ≤ q₀*z →
        part v (x+y+z) (a+b+c) ≤
          C*(x/(x+y+z))^S.a*part v x a + C*(part v y b + part v z c) := by
  obtain ⟨q₁,C₁,hq₁,hC₁,h₁⟩ := h.tripling
  obtain ⟨q₂,C₂,hq₂,hC₂,h₂⟩ := h.power
  let q₀ := min q₁ q₂
  have hq₀ : 0 < q₀ := lt_min hq₁ hq₂
  have hb : ∀ q, 0 ≤ q → q ≤ q₀ → BddAbove (values v q) := fun q hq hq' =>
    (h.phi_mono hq hq' (h₁ q₀ hq₀ (min_le_left _ _)).1).1
  have hv : ∀ x d : ℝ, 0 ≤ x → |d| ≤ q₀*x → |d|/x ≤ q₀ := fun x d hx hd =>
    div_le_of_le_mul₀ hx hq₀.le hd
  have hn : ∀ x d : ℝ, 0 ≤ x → |d| ≤ q₀*x → 0 ≤ part v x d := fun x d hx hd =>
    mul_nonneg hx (phi_nonneg (hb _ (div_nonneg (abs_nonneg d) hx) (hv x d hx hd)))
  let C := max 1 (C₁*max 1 C₂)
  have hC : C₁ ≤ C := (le_mul_of_one_le_right hC₁.le (le_max_left _ _)).trans (le_max_right _ _)
  have hC' : C₁*C₂ ≤ C :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hC₁.le).trans (le_max_right _ _)
  have hC₀ : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨q₀,C,hq₀,le_max_left _ _,hn,?_⟩
  intro x y z a b c hx hy hz ha hb' hc
  set L := x+y+z with hLdef
  have hL : 0 < L := by linarith
  have hA := hn x a hx.le ha
  have hB := hn y b hy hb'
  have hD := hn z c hz hc
  have hr : 0 ≤ (x/L)^S.a := Real.rpow_nonneg (div_nonneg hx.le hL.le) _
  -- replace the total displacement by three times one of its parts
  have key : ∀ w e : ℝ, 0 ≤ w → w ≤ L → |e| ≤ q₀*w → e ≠ 0 → |a+b+c| ≤ 3*|e| →
      part v L (a+b+c) ≤ C₁*(L*phi v (|e|/L)) := by
    intro w e hw hwL he he₀ ht
    have hp : 0 < |e|/L := div_pos (abs_pos.mpr he₀) hL
    have hq : |e|/L ≤ q₀ := (div_le_iff₀ hL).mpr
      (he.trans (mul_le_mul_of_nonneg_left hwL hq₀.le))
    obtain ⟨-,h₃,h₄⟩ := h₁ _ hp (hq.trans (min_le_left _ _))
    have h₅ := (h.phi_mono (div_nonneg (abs_nonneg _) hL.le)
      (show |a+b+c|/L ≤ 3*(|e|/L) by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right ht hL.le) h₃).2
    calc L*phi v (|a+b+c|/L) ≤ L*(C₁*phi v (|e|/L)) :=
          mul_le_mul_of_nonneg_left (h₅.trans h₄) hL.le
      _ = _ := by ring
  -- a part of length w
  have plain : ∀ w e : ℝ, 0 ≤ w → w ≤ L → |e| ≤ q₀*w → |a+b+c| ≤ 3*|e| →
      part v L (a+b+c) ≤ C*part v w e := by
    intro w e hw hwL he ht
    rcases eq_or_ne e 0 with rfl|he₀
    · have : a+b+c = 0 := by simpa using ht
      rw [this,part,part,abs_zero,zero_div,zero_div,phi_at_zero h,mul_zero,mul_zero,mul_zero]
    have hw₀ : 0 < w := by
      refine lt_of_le_of_ne hw fun h0 => he₀ ?_
      rw [← h0,mul_zero] at he
      exact abs_nonpos_iff.mp he
    have h₃ := phi_scale h (hb _ (div_nonneg (abs_nonneg e) hw) (hv w e hw he))
      (div_nonneg hw hL.le) ((div_le_one hL).mpr hwL)
    have e₁ : w/L*(|e|/w) = |e|/L := by field_simp
    rw [e₁] at h₃
    calc _ ≤ C₁*(L*phi v (|e|/L)) := key w e hw hwL he he₀ ht
      _ ≤ C₁*(L*(w/L*phi v (|e|/w))) := by gcongr
      _ = C₁*part v w e := by unfold part; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (hn w e hw he)
  rcases one_third a b c with ht|ht|ht
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hC₀.le (add_nonneg hB hD)))
    have hxL : x ≤ L := by linarith
    rcases eq_or_ne a 0 with rfl|ha₀
    · have h0 := plain x 0 hx.le hxL ha ht
      have e₀ : part v x 0 = 0 := by simp [part,phi_at_zero h]
      rw [e₀,mul_zero] at h0 ⊢
      exact h0
    have hp : 0 < |a|/x := div_pos (abs_pos.mpr ha₀) hx
    have h₃ := (h₂ _ hp ((hv x a hx.le ha).trans (min_le_right _ _)) (x/L) (div_pos hx hL)
      ((div_le_one hL).mpr hxL)).2.2
    have e₁ : x/L*(|a|/x) = |a|/L := by field_simp
    rw [e₁,Real.rpow_add (div_pos hx hL),Real.rpow_one] at h₃
    calc _ ≤ C₁*(L*phi v (|a|/L)) := key x a hx.le hxL ha ha₀ ht
      _ ≤ C₁*(L*(C₂*(x/L*(x/L)^S.a)*phi v (|a|/x))) := by gcongr
      _ = C₁*C₂*((x/L)^S.a*part v x a) := by unfold part; field_simp
      _ ≤ C*((x/L)^S.a*part v x a) := mul_le_mul_of_nonneg_right hC' (mul_nonneg hr hA)
      _ = _ := by ring
  · have h₃ := plain y b hy (by linarith) hb' ht
    have h₄ : 0 ≤ C*(x/L)^S.a*part v x a := mul_nonneg (mul_nonneg hC₀.le hr) hA
    have h₅ : 0 ≤ C*part v z c := mul_nonneg hC₀.le hD
    linarith
  · have h₃ := plain z c hz (by linarith) hc ht
    have h₄ : 0 ≤ C*(x/L)^S.a*part v x a := mul_nonneg (mul_nonneg hC₀.le hr) hA
    have h₅ : 0 ≤ C*part v y b := mul_nonneg hC₀.le hB
    linarith

/-- E:tt-contraction. The costs P, Q, R of the parts add up to the cost of the whole.
The lower bound is used on the parts and the upper bound on the whole. -/
lemma contraction (h : Standing S v) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ q₀ K τ D : ℝ, 0 < q₀ ∧ 1 ≤ K ∧ 0 ≤ τ ∧ τ < 1 ∧ 0 < D ∧
      ∀ x y z a b e P Q R E : ℝ, 0 < x → 0 ≤ y → 0 ≤ z → K*x ≤ x+y+z →
        |a| ≤ q₀*x → |b| ≤ q₀*y → |e| ≤ q₀*z → 0 ≤ E →
        c*part v x a - E ≤ P → c*part v y b - E ≤ Q → c*part v z e - E ≤ R →
        P+Q+R ≤ C*part v (x+y+z) (a+b+e) + E → P ≤ τ*(P+Q+R) + D*E := by
  obtain ⟨q₀,C₁,hq₀,hC₁,hn,hthree⟩ := three_parts h
  have hC₁' : 0 < C₁ := by linarith
  let F := C*C₁/c
  have hF : 0 < F := by positivity
  let K := max 1 ((2*F)^(S.a⁻¹))
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 < K := by linarith
  have hKF : 2*F ≤ K^S.a := by
    have h₁ := Real.rpow_le_rpow (by positivity) (le_max_right 1 ((2*F)^(S.a⁻¹))) h.a_pos.le
    rwa [Real.rpow_inv_rpow (by positivity) h.a_pos.ne'] at h₁
  let G := max 1 F
  have hG : 1 ≤ G := le_max_left _ _
  have hG' : 0 < G-1/2 := by linarith
  refine ⟨q₀,K,(G-1)/(G-1/2),(2*G+3/2)/(G-1/2),hq₀,hK,div_nonneg (by linarith) hG'.le,
    (div_lt_one hG').mpr (by linarith),div_pos (by linarith) hG',?_⟩
  intro x y z a b e P Q R E hx hy hz hKx ha hb he hE hP hQ hR hT
  have hL : 0 < x+y+z := by linarith
  have hA := hn x a hx.le ha
  have hB := hn y b hy hb
  have hD := hn z e hz he
  have hs : F*(x/(x+y+z))^S.a ≤ 1/2 := by
    have h₁ : x/(x+y+z) ≤ 1/K := by
      rw [div_le_div_iff₀ hL hK₀]
      linarith
    have h₂ := Real.rpow_le_rpow (div_nonneg hx.le hL.le) h₁ h.a_pos.le
    rw [Real.div_rpow zero_le_one hK₀.le,Real.one_rpow] at h₂
    calc _ ≤ F*(1/K^S.a) := mul_le_mul_of_nonneg_left h₂ hF.le
      _ ≤ 1/2 := by
        rw [mul_one_div,div_le_iff₀ (by positivity)]
        linarith
  have h₁ : c*part v x a ≤ P+E := by linarith
  have h₂ : c*(part v y b+part v z e) ≤ Q+R+2*E := by linarith
  have h₃ : 0 ≤ P+E := (mul_nonneg hc.le hA).trans h₁
  have h₄ : 0 ≤ Q+R+2*E := (mul_nonneg hc.le (add_nonneg hB hD)).trans h₂
  have h₅ : P+Q+R ≤ 1/2*(P+E)+G*(Q+R+2*E)+E := by
    have e₁ := mul_le_mul_of_nonneg_left (hthree x y z a b e hx hy hz ha hb he) hC.le
    have e₂ : C*(C₁*(x/(x+y+z))^S.a*part v x a+C₁*(part v y b+part v z e)) =
        F*(x/(x+y+z))^S.a*(c*part v x a)+F*(c*(part v y b+part v z e)) := by
      change _ = C*C₁/c*_*_+C*C₁/c*_
      field_simp
    rw [e₂] at e₁
    have e₃ : F*(x/(x+y+z))^S.a*(c*part v x a) ≤ 1/2*(P+E) :=
      mul_le_mul hs h₁ (mul_nonneg hc.le hA) (by norm_num)
    have e₄ : F*(c*(part v y b+part v z e)) ≤ G*(Q+R+2*E) :=
      mul_le_mul (le_max_right _ _) h₂ (mul_nonneg hc.le (add_nonneg hB hD)) (by linarith)
    linarith
  have h₆ : P*(G-1/2) ≤ (G-1)*(P+Q+R)+(2*G+3/2)*E := by linarith
  calc P ≤ ((G-1)*(P+Q+R)+(2*G+3/2)*E)/(G-1/2) := (le_div_iff₀ hG').mpr h₆
    _ = _ := by ring

/-- Sum the errors of successive enlargements. -/
lemma enlarge {P : ℕ → ℝ} {τ D E : ℝ} (hτ : 0 ≤ τ) (hτ' : τ < 1) (hE : 0 ≤ D*E) {n : ℕ}
    (h : ∀ j < n, P j ≤ τ*P (j+1)+D*E) : P 0 ≤ τ^n*P n+D*E/(1-τ) := by
  have h₀ : 0 < 1-τ := by linarith
  have hr : ∀ j ≤ n, P 0 ≤ τ^j*P j+D*E/(1-τ)*(1-τ^j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h₁ := mul_le_mul_of_nonneg_left (h j (by omega)) (pow_nonneg hτ j)
      have h₂ := ih (by omega)
      have e : D*E/(1-τ)*(1-τ^(j+1)) = D*E/(1-τ)*(1-τ^j)+τ^j*(D*E) := by
        field_simp
        ring
      rw [e,pow_succ]
      linarith
  refine (hr n le_rfl).trans (add_le_add_right ?_ _)
  exact mul_le_of_le_one_right (div_nonneg hE h₀.le) (by linarith [pow_nonneg hτ n])

end TetrominoDeposition.Shells.Tilted
