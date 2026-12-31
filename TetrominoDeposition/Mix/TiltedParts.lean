/-
Le Chen. Towards L:mix-a38: the largest part of a path, with constants
common to all fractions. The proofs are those of `Shells/Tilted/Contraction` and
`Shells/Tilted/Pieces`. There the constants depend on one scale; here they depend only on the
numbers C₁ and θ₁ of the shape, and the cut-off velocity V may depend on the fraction. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Shells.Tilted.Pieces

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.TiltedParts

open Shells.Variables (kappa)
open Shells.Dual Shells.Tilted

/-- What the proofs use of the dual cost up to the velocity V. -/
structure Shape (v : ℝ → ℝ) (V C₁ θ₁ : ℝ) : Prop where
  gain : ∀ p, 0 ≤ kappa v p
  even : ∀ p, kappa v |p| = kappa v p
  finite : ∀ q, 0 ≤ q → q ≤ V → BddAbove (values v q)
  triple : ∀ q, 0 < q → 3 * q ≤ V → phi v (3 * q) ≤ C₁ * phi v q
  power : ∀ l q, 0 < l → l ≤ 1 → 0 < q → q ≤ V → phi v (l * q) ≤ C₁ * l ^ (1 + θ₁) * phi v q

variable {v : ℝ → ℝ} {V C₁ θ₁ : ℝ}

lemma Shape.mono (h : Shape v V C₁ θ₁) {q q' : ℝ} (hq : 0 ≤ q) (hqq : q ≤ q') (hV : q' ≤ V) :
    phi v q ≤ phi v q' := by
  refine phi_le fun p => ?_
  have h₁ : p * q ≤ |p| * q' := (mul_le_mul_of_nonneg_right (le_abs_self p) hq).trans
    (mul_le_mul_of_nonneg_left hqq (abs_nonneg p))
  have h₂ := value_le_phi (h.finite q' (hq.trans hqq) hV) |p|
  rw [h.even] at h₂
  linarith

lemma Shape.zero (h : Shape v V C₁ θ₁) : phi v 0 = 0 := by
  have hv : ∀ p, p*0-kappa v p ≤ 0 := fun p => by
    rw [mul_zero,zero_sub]
    exact neg_nonpos.mpr (h.gain p)
  exact le_antisymm (phi_le hv) (phi_nonneg (bddAbove_values hv))

/-- Convexity at zero. -/
lemma Shape.scale (h : Shape v V C₁ θ₁) {q s : ℝ} (hb : BddAbove (values v q)) (hs : 0 ≤ s)
    (hs' : s ≤ 1) : phi v (s*q) ≤ s*phi v q := by
  refine phi_le fun p => ?_
  have h₁ := mul_le_mul_of_nonneg_left (value_le_phi hb p) hs
  have h₂ : s*kappa v p ≤ kappa v p := mul_le_of_le_one_left (h.gain p) hs'
  linarith

lemma Shape.part_nonneg (h : Shape v V C₁ θ₁) {x d : ℝ} (hx : 0 ≤ x) (hV : 0 ≤ V)
    (hd : |d| ≤ V/3*x) : 0 ≤ part v x d :=
  mul_nonneg hx (phi_nonneg (h.finite _ (div_nonneg (abs_nonneg d) hx)
    ((div_le_of_le_mul₀ hx (by positivity) hd).trans (by linarith))))

/-- The cost of a whole against its short part and the two other parts. -/
lemma three_parts (h : Shape v V C₁ θ₁) (hV : 0 < V) (hC₁₁ : 1 ≤ C₁) {x y z a b c : ℝ}
    (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : |a| ≤ V/3*x) (hb' : |b| ≤ V/3*y)
    (hc : |c| ≤ V/3*z) :
    part v (x+y+z) (a+b+c) ≤
      C₁^2*(x/(x+y+z))^θ₁*part v x a + C₁^2*(part v y b + part v z c) := by
  obtain ⟨q₀,hq₀⟩ : ∃ q₀ : ℝ, q₀ = V/3 := ⟨_,rfl⟩
  rw [← hq₀] at ha hb' hc
  have hq₀p : 0 < q₀ := by rw [hq₀]; positivity
  have hqV : q₀ ≤ V := by linarith
  have hC₁ : 0 < C₁ := by linarith
  have hb : ∀ q, 0 ≤ q → q ≤ q₀ → BddAbove (values v q) := fun q hq hq' =>
    h.finite q hq (hq'.trans hqV)
  have hv : ∀ x d : ℝ, 0 ≤ x → |d| ≤ q₀*x → |d|/x ≤ q₀ := fun x d hx hd =>
    div_le_of_le_mul₀ hx hq₀p.le hd
  have hn : ∀ x d : ℝ, 0 ≤ x → |d| ≤ q₀*x → 0 ≤ part v x d := fun x d hx hd =>
    h.part_nonneg hx hV.le (by rwa [← hq₀])
  have hC : C₁ ≤ C₁^2 := by nlinarith
  have hC' : C₁*C₁ ≤ C₁^2 := (sq C₁).ge
  have hC₀ : 0 < C₁^2 := by positivity
  set L := x+y+z with hLdef
  have hL : 0 < L := by linarith
  have hA := hn x a hx.le ha
  have hB := hn y b hy hb'
  have hD := hn z c hz hc
  have hr : 0 ≤ (x/L)^θ₁ := Real.rpow_nonneg (div_nonneg hx.le hL.le) _
  -- replace the total displacement by three times one of its parts
  have key : ∀ w e : ℝ, 0 ≤ w → w ≤ L → |e| ≤ q₀*w → e ≠ 0 → |a+b+c| ≤ 3*|e| →
      part v L (a+b+c) ≤ C₁*(L*phi v (|e|/L)) := by
    intro w e hw hwL he he₀ ht
    have hp : 0 < |e|/L := div_pos (abs_pos.mpr he₀) hL
    have hq : |e|/L ≤ q₀ := (div_le_iff₀ hL).mpr
      (he.trans (mul_le_mul_of_nonneg_left hwL hq₀p.le))
    have h₃ : 3*(|e|/L) ≤ V := by rw [hq₀] at hq; linarith
    have h₄ := h.triple _ hp h₃
    have h₅ := h.mono (div_nonneg (abs_nonneg _) hL.le)
      (show |a+b+c|/L ≤ 3*(|e|/L) by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right ht hL.le) h₃
    calc L*phi v (|a+b+c|/L) ≤ L*(C₁*phi v (|e|/L)) :=
          mul_le_mul_of_nonneg_left (h₅.trans h₄) hL.le
      _ = _ := by ring
  -- a part of length w
  have plain : ∀ w e : ℝ, 0 ≤ w → w ≤ L → |e| ≤ q₀*w → |a+b+c| ≤ 3*|e| →
      part v L (a+b+c) ≤ C₁^2*part v w e := by
    intro w e hw hwL he ht
    rcases eq_or_ne e 0 with rfl|he₀
    · have : a+b+c = 0 := by simpa using ht
      rw [this,part,part,abs_zero,zero_div,zero_div,h.zero,mul_zero,mul_zero,mul_zero]
    have hw₀ : 0 < w := by
      refine lt_of_le_of_ne hw fun h0 => he₀ ?_
      rw [← h0,mul_zero] at he
      exact abs_nonpos_iff.mp he
    have h₃ := h.scale (hb _ (div_nonneg (abs_nonneg e) hw) (hv w e hw he))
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
      have e₀ : part v x 0 = 0 := by simp [part,h.zero]
      rw [e₀,mul_zero] at h0 ⊢
      exact h0
    have hp : 0 < |a|/x := div_pos (abs_pos.mpr ha₀) hx
    have h₃ := h.power (x/L) _ (div_pos hx hL) ((div_le_one hL).mpr hxL) hp
      ((hv x a hx.le ha).trans hqV)
    have e₁ : x/L*(|a|/x) = |a|/L := by field_simp
    rw [e₁,Real.rpow_add (div_pos hx hL),Real.rpow_one] at h₃
    calc _ ≤ C₁*(L*phi v (|a|/L)) := key x a hx.le hxL ha ha₀ ht
      _ ≤ C₁*(L*(C₁*(x/L*(x/L)^θ₁)*phi v (|a|/x))) := by gcongr
      _ = C₁*C₁*((x/L)^θ₁*part v x a) := by unfold part; field_simp
      _ ≤ C₁^2*((x/L)^θ₁*part v x a) := mul_le_mul_of_nonneg_right hC' (mul_nonneg hr hA)
      _ = _ := by ring
  · have h₃ := plain y b hy (by linarith) hb' ht
    have h₄ : 0 ≤ C₁^2*(x/L)^θ₁*part v x a := mul_nonneg (mul_nonneg hC₀.le hr) hA
    have h₅ : 0 ≤ C₁^2*part v z c := mul_nonneg hC₀.le hD
    linarith
  · have h₃ := plain z c hz (by linarith) hc ht
    have h₄ : 0 ≤ C₁^2*(x/L)^θ₁*part v x a := mul_nonneg (mul_nonneg hC₀.le hr) hA
    have h₅ : 0 ≤ C₁^2*part v y b := mul_nonneg hC₀.le hB
    linarith

/-- E:tt-contraction with the constants first. The costs P, Q, R of the parts add up to the cost of
the whole. The lower bound is used on the parts and the upper bound on the whole. -/
lemma contraction {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hC₁ : 1 ≤ C₁) (hθ : 0 < θ₁) :
    ∃ K τ D : ℝ, 1 ≤ K ∧ 0 ≤ τ ∧ τ < 1 ∧ 0 < D ∧
      ∀ (v : ℝ → ℝ) (V : ℝ), Shape v V C₁ θ₁ → 0 < V →
      ∀ x y z a b e P Q R E : ℝ, 0 < x → 0 ≤ y → 0 ≤ z → K*x ≤ x+y+z →
        |a| ≤ V/3*x → |b| ≤ V/3*y → |e| ≤ V/3*z → 0 ≤ E →
        c*part v x a - E ≤ P → c*part v y b - E ≤ Q → c*part v z e - E ≤ R →
        P+Q+R ≤ C*part v (x+y+z) (a+b+e) + E → P ≤ τ*(P+Q+R) + D*E := by
  obtain ⟨C₂,hC₂⟩ : ∃ C₂ : ℝ, C₂ = C₁^2 := ⟨_,rfl⟩
  have hC₂' : 0 < C₂ := by rw [hC₂]; positivity
  let F := C*C₂/c
  have hF : 0 < F := by positivity
  let K := max 1 ((2*F)^(θ₁⁻¹))
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 < K := by linarith
  have hKF : 2*F ≤ K^θ₁ := by
    have h₁ := Real.rpow_le_rpow (by positivity) (le_max_right 1 ((2*F)^(θ₁⁻¹))) hθ.le
    rwa [Real.rpow_inv_rpow (by positivity) hθ.ne'] at h₁
  let G := max 1 F
  have hG : 1 ≤ G := le_max_left _ _
  have hG' : 0 < G-1/2 := by linarith
  refine ⟨K,(G-1)/(G-1/2),(2*G+3/2)/(G-1/2),hK,div_nonneg (by linarith) hG'.le,
    (div_lt_one hG').mpr (by linarith),div_pos (by linarith) hG',?_⟩
  intro v V h hV x y z a b e P Q R E hx hy hz hKx ha hb he hE hP hQ hR hT
  have hL : 0 < x+y+z := by linarith
  have hA := h.part_nonneg hx.le hV.le ha
  have hB := h.part_nonneg hy hV.le hb
  have hD := h.part_nonneg hz hV.le he
  have hs : F*(x/(x+y+z))^θ₁ ≤ 1/2 := by
    have h₁ : x/(x+y+z) ≤ 1/K := by
      rw [div_le_div_iff₀ hL hK₀]
      linarith
    have h₂ := Real.rpow_le_rpow (div_nonneg hx.le hL.le) h₁ hθ.le
    rw [Real.div_rpow zero_le_one hK₀.le,Real.one_rpow] at h₂
    calc _ ≤ F*(1/K^θ₁) := mul_le_mul_of_nonneg_left h₂ hF.le
      _ ≤ 1/2 := by
        rw [mul_one_div,div_le_iff₀ (by positivity)]
        linarith
  have h₁ : c*part v x a ≤ P+E := by linarith
  have h₂ : c*(part v y b+part v z e) ≤ Q+R+2*E := by linarith
  have h₃ : 0 ≤ P+E := (mul_nonneg hc.le hA).trans h₁
  have h₄ : 0 ≤ Q+R+2*E := (mul_nonneg hc.le (add_nonneg hB hD)).trans h₂
  have h₅ : P+Q+R ≤ 1/2*(P+E)+G*(Q+R+2*E)+E := by
    have e₁ := mul_le_mul_of_nonneg_left (three_parts h hV hC₁ hx hy hz ha hb he) hC.le
    have e₂ : C*(C₂*(x/(x+y+z))^θ₁*part v x a+C₂*(part v y b+part v z e)) =
        F*(x/(x+y+z))^θ₁*(c*part v x a)+F*(c*(part v y b+part v z e)) := by
      change _ = C*C₂/c*_*_+C*C₂/c*_
      field_simp
    rw [← hC₂,e₂] at e₁
    have e₃ : F*(x/(x+y+z))^θ₁*(c*part v x a) ≤ 1/2*(P+E) :=
      mul_le_mul hs h₁ (mul_nonneg hc.le hA) (by norm_num)
    have e₄ : F*(c*(part v y b+part v z e)) ≤ G*(Q+R+2*E) :=
      mul_le_mul (le_max_right _ _) h₂ (mul_nonneg hc.le (add_nonneg hB hD)) (by linarith)
    linarith
  have h₆ : P*(G-1/2) ≤ (G-1)*(P+Q+R)+(2*G+3/2)*E := by linarith
  calc P ≤ ((G-1)*(P+Q+R)+(2*G+3/2)*E)/(G-1/2) := (le_div_iff₀ hG').mpr h₆
    _ = _ := by ring

/-- The largest part, constants first. Here T bounds the total cost and E the error on all
blocks. -/
lemma largest_piece {c₀ C₀ : ℝ} (hc : 0 < c₀) (hC : 0 < C₀) (hC₁ : 1 ≤ C₁) (hθ₁ : 0 < θ₁) :
    ∃ G θ : ℝ, 0 < G ∧ 0 < θ ∧
      ∀ (v : ℝ → ℝ) (V : ℝ), Shape v V C₁ θ₁ → 0 < V →
      ∀ (m : ℕ) (r E T : ℝ) (c d : ℕ → ℝ), 0 < r → 0 ≤ E → 0 ≤ T →
        (∀ a n, a+n ≤ m → |block d a n| ≤ V/3*(n*r)) →
        (∀ a n, a+n ≤ m → c₀*part v (n*r) (block d a n) - E ≤ block c a n) →
        (∀ a n, a+n ≤ m → block c a n ≤ C₀*part v (n*r) (block d a n) + E) →
        block c 0 m ≤ T → ∀ i < m, c i ≤ G*((m:ℝ)^(-θ)*T + E) := by
  obtain ⟨K,τ,D,hK,hτ,hτ',hD,hcon⟩ := contraction (C₁ := C₁) (θ₁ := θ₁) hc hC hC₁ hθ₁
  let N := ⌈K⌉₊+1
  have hKN : K ≤ N := (Nat.le_ceil K).trans (by simp [N])
  have hN : 1 < N := Nat.succ_lt_succ (Nat.ceil_pos.mpr (by linarith))
  let σ := max τ (1/2)
  have hσ : 0 < σ := lt_max_of_lt_right (by norm_num)
  have hσ' : σ < 1 := max_lt hτ' (by norm_num)
  obtain ⟨θ,hθ,hpow⟩ := log_power hσ hσ' hN
  have h₁ : 0 < 1-τ := by linarith
  refine ⟨max σ⁻¹ (2+D/(1-τ)),θ,
    lt_max_of_lt_left (inv_pos.mpr hσ),hθ,?_⟩
  intro v V h hV m r E T c d hr hE hT hw hl hu htot i hi
  have hm : 0 < m := by omega
  have hlow : ∀ a n, a+n ≤ m → -E ≤ block c a n := fun a n han => by
    have h₂ := mul_nonneg hc.le (h.part_nonneg (by positivity) hV.le (hw a n han))
    linarith [hl a n han]
  -- one enlargement
  have grow : ∀ a n y z : ℕ, 0 < n → K*n ≤ (y+n+z:ℕ) → a+(y+n+z) ≤ m →
      block c (a+y) n ≤ τ*block c a (y+n+z)+D*E := by
    intro a n y z hn₀ hKn ham
    have hn' : (0:ℝ) < n := by exact_mod_cast hn₀
    have e : ∀ c : ℕ → ℝ, block c a (y+n+z) =
        block c (a+y) n+block c a y+block c (a+y+n) z := fun c => by
      rw [block_add,block_add,← add_assoc]
      ring
    have e' : ((y+n+z:ℕ):ℝ)*r = n*r+y*r+z*r := by push_cast; ring
    have hu' := hu a (y+n+z) ham
    rw [e d,e',e c] at hu'
    rw [e c]
    refine hcon v V h hV (n*r) (y*r) (z*r) _ _ _ _ _ _ E (by positivity) (by positivity)
      (by positivity)
      ?_ (hw _ _ (by omega)) (hw _ _ (by omega)) (hw _ _ (by omega)) hE
      (hl _ _ (by omega)) (hl _ _ (by omega)) (hl _ _ (by omega)) hu'
    rw [← e',← mul_assoc]
    exact mul_le_mul_of_nonneg_right hKn hr.le
  let n := Nat.log N m
  have hnm : N^n ≤ m := Nat.pow_log_le_self N hm.ne'
  let s : ℕ → ℕ := fun j => min i (m-N^j)
  have hstep : ∀ j < n, block c (s j) (N^j) ≤ τ*block c (s (j+1)) (N^(j+1))+D*E := by
    intro j hj
    have hle : N^(j+1) ≤ m := (Nat.pow_le_pow_right (by omega) hj).trans hnm
    have hNj : 0 < N^j := pow_pos (by omega) j
    have hlt : N^j ≤ N^(j+1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ j)
    have h₂ : s (j+1) ≤ s j := by simp only [s]; omega
    have h₃ : s j+N^j ≤ s (j+1)+N^(j+1) := by simp only [s]; omega
    have h₄ : s (j+1)+N^(j+1) ≤ m := by simp only [s]; omega
    have e : (s j-s (j+1))+N^j+(s (j+1)+N^(j+1)-(s j+N^j)) = N^(j+1) := by omega
    have := grow (s (j+1)) (N^j) (s j-s (j+1)) (s (j+1)+N^(j+1)-(s j+N^j)) hNj (by
      rw [e,pow_succ]
      push_cast
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hKN (by positivity)) (by rw [e]; exact h₄)
    rwa [e,Nat.add_sub_cancel' h₂] at this
  have hen := enlarge (P := fun j => block c (s j) (N^j)) hτ hτ' (by positivity) hstep
  have e₀ : block c (s 0) (N^0) = c i := by
    have : s 0 = i := by simp only [s,pow_zero]; omega
    rw [this,pow_zero,block_one]
  have hlast : block c (s n) (N^n) ≤ T+2*E := by
    have h₂ : s n+N^n ≤ m := by simp only [s]; omega
    have e : block c 0 m = block c 0 (s n)+block c (s n) (N^n)+
        block c (s n+N^n) (m-(s n+N^n)) := by
      conv_lhs => rw [show m = s n+N^n+(m-(s n+N^n)) by omega]
      rw [block_add,block_add,zero_add,zero_add]
    have a₁ := hlow 0 (s n) (by omega)
    have a₂ := hlow (s n+N^n) (m-(s n+N^n)) (by omega)
    linarith
  change block c (s 0) (N^0) ≤ τ^n*block c (s n) (N^n)+_ at hen
  rw [e₀] at hen
  have hpn : τ^n ≤ 1 := pow_le_one₀ hτ hτ'.le
  have hτσ : τ^n ≤ σ⁻¹*(m:ℝ)^(-θ) :=
    (pow_le_pow_left₀ hτ (le_max_left _ _) n).trans (hpow m hm)
  have hmθ : 0 ≤ (m:ℝ)^(-θ) := by positivity
  calc c i ≤ τ^n*(T+2*E)+D*E/(1-τ) :=
        hen.trans (add_le_add_left (mul_le_mul_of_nonneg_left hlast (pow_nonneg hτ n)) _)
    _ = τ^n*T+τ^n*(2*E)+D/(1-τ)*E := by ring
    _ ≤ σ⁻¹*(m:ℝ)^(-θ)*T+1*(2*E)+D/(1-τ)*E := by gcongr
    _ = σ⁻¹*((m:ℝ)^(-θ)*T)+(2+D/(1-τ))*E := by ring
    _ ≤ max σ⁻¹ (2+D/(1-τ))*((m:ℝ)^(-θ)*T)+max σ⁻¹ (2+D/(1-τ))*E := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = _ := by ring

end TetrominoDeposition.Mix.TiltedParts
