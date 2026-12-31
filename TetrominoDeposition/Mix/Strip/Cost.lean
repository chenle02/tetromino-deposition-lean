/-
Le Chen. L:mix-a71: the bounds of one slab with costs in launches. The
unit of cost is b = A/d and the unit of space is A², as in the statement. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Strip.Numbers
public import TetrominoDeposition.Shells.Lines.StepLogs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Strip

open Cell (AxisZ)
open Shells Shells.Lines
open GainLinks (Links)

variable {κ : Const}

lemma cost_le (U : Units κ) {p : History} {c s : ℝ} :
    U.cost p ≤ c*U.S.B s ↔ p.cost U.v ≤ c*U.b s := by
  rw [Units.cost,← U.b_eq,mul_left_comm]
  exact mul_le_mul_iff_right₀ U.d_pos

lemma le_cost (U : Units κ) {p : History} {c s : ℝ} :
    c*U.S.B s ≤ U.cost p ↔ c*U.b s ≤ p.cost U.v := by
  rw [Units.cost,← U.b_eq,mul_left_comm]
  exact mul_le_mul_iff_right₀ U.d_pos

/-- Cheap connections in a panel. -/
theorem connect {D C u ε : ℝ} {k : ℕ}
    (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k) (hε : ε ∈ Ioo (0:ℝ) (1/4)) :
    Ev κ fun U s => ∀ (a y : ℝ) (X : AxisZ),
      U.Comparison ε C k a s y u X →
      ∀ c e : Layer, IsLayer none c → IsLayer none e → a ≤ time c → time e ≤ a+s →
        s/8 ≤ time e-time c → ∀ i j : ℤ, |(i:ℝ)-y| ≤ D*U.S.W s → |(j:ℝ)-y| ≤ D*U.S.W s →
          ∃ p, Endpoints X none c e i j p ∧
            p.cost U.v ≤ (2*κ.C*(1+16*D)^κ.m+exitError κ D C u k)*U.b s := by
  filter_upwards [scaled_connect hD hu hC hk hε] with ⟨U,s⟩ h
  dsimp only at h ⊢
  intro a y X hX c e hc he ha hb hd i j hi hj
  obtain ⟨p,hp,hv⟩ := h a y X hX c e hc he ha hb hd i j hi hj
  exact ⟨p,hp,(cost_le U).1 hv⟩

/-- The range of a part of bounded cost. -/
theorem outer_range :
    Ev κ fun U T => ∀ (ε C D u a y E : ℝ) (k : ℕ) (X : AxisZ) (p : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      U.Comparison ε C k a T y u X →
      p.Valid X none → a ≤ time p.first → time p.last ≤ a+T →
      min |(p.start:ℝ)-y| |(p.finish:ℝ)-y| ≤ D*U.S.W T → p.cost U.v ≤ E*U.b T →
        |(p.start:ℝ)-y| ≤ wider κ D C u E k*U.S.W T ∧
        |(p.finish:ℝ)-y| ≤ wider κ D C u E k*U.S.W T ∧
        ∀ c, p.On none c → |(p.site c:ℝ)-p.finish| ≤
          2*κ.C*(E+2*(exitError κ (wider κ D C u E k) C u k+3))*U.S.W T := by
  filter_upwards [scaled_outer_range] with ⟨U,T⟩ h
  dsimp only at h ⊢
  intro ε C D u a y E k X p h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ hm hE
  exact h ε C D u a y E k X p h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ hm ((cost_le U).2 hE)

/-- Every part with an end in a box costs at least a multiple of -b. -/
theorem part_floor :
    Ev κ fun U T => ∀ (ε C D u a y : ℝ) (k : ℕ) (X : AxisZ) (p : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u →
      U.Comparison ε C k a T y u X → p.Valid X none →
      a ≤ time p.first → time p.last ≤ a+T →
      min |(p.start:ℝ)-y| |(p.finish:ℝ)-y| ≤ D*U.S.W T →
        -((exitError κ D C u k+3)*U.b T) ≤ p.cost U.v := by
  filter_upwards [scaled_part_floor] with ⟨U,T⟩ h
  dsimp only at h ⊢
  intro ε C D u a y k X p h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hm
  have := h ε C D u a y k X p h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hm
  rw [← neg_mul] at this ⊢
  exact (le_cost U).1 this

/-- An old part of length T between two boxes, with the adjustment σ for each panel. -/
theorem old_dear :
    Ev κ fun U T => ∀ (ε C D u a y y' σ s₀ r δ β θ lam M m : ℝ) (k K : ℕ) (X : AxisZ)
      (o : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      U.Comparison ε C k a T y u X → U.Comparison ε C k a T y' u X →
      o.Valid X none → a ≤ time o.first → time o.last ≤ a+T →
      |(o.start:ℝ)-y| ≤ D*U.S.W T → |(o.finish:ℝ)-y'| ≤ D*U.S.W T →
      0 < K → 0 < U.b r → σ*K = s₀*U.b r → 0 ≤ s₀ → 0 ≤ m → 0 < β → 0 ≤ δ →
      2*((exitError κ D C u k+3)*U.b T) ≤ lam*U.b r →
      (m < θ*K → U.b T ≤ β*U.b r ∧
        ∃ c, o.On none c ∧ δ*U.S.W r ≤ |(o.site c:ℝ)-o.finish|) →
      M+lam+s₀/K ≤ s₀*θ → M+lam+s₀/K ≤ δ/(2*κ.C*β) →
        M*U.b r ≤ o.cost U.v+σ*(m-1) := by
  filter_upwards [scaled_old_dear] with ⟨U,T⟩ h
  dsimp only at h ⊢
  intro ε C D u a y y' σ s₀ r δ β θ lam M m k K X o h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ h₁₁ h₁₂ h₁₃ hK hr
    hσ hs hm hβ hδ hl far long short
  have hd := U.d_pos
  have e := U.b_eq r
  have eT := U.b_eq T
  have key {x y : ℝ} : x*U.b T ≤ y*U.b r ↔ x*U.S.B T ≤ y*U.S.B r := by
    rw [← e,← eT,mul_left_comm,mul_left_comm y]
    exact (mul_le_mul_iff_right₀ hd).symm
  have := h ε C D u a y y' (U.d*σ) s₀ r δ β θ lam M m k K X o h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ h₁₁
    h₁₂ h₁₃ hK (U.B_pos r) (by rw [mul_assoc,hσ,← e]; ring) hs hm hβ hδ
    (by rw [← mul_assoc] at hl ⊢; exact key.1 hl)
    (fun hj => ⟨by
      have := (key (x := 1)).1 ((one_mul _).trans_le (far hj).1)
      rwa [one_mul] at this,(far hj).2⟩) long short
  rw [Units.cost,← e] at this
  refine le_of_mul_le_mul_left ?_ hd
  linarith

/-- The width grows at most like the time. -/
theorem width_ratio (U : Units κ) {r s t : ℝ} (hs : κ.t₀ ≤ U.α*s) (hr : s ≤ r) (ht : s = r*t) :
    U.S.W r*t ≤ U.S.W s := by
  have hs₀ := U.pos_of_ge hs
  have hr₀ := hs₀.trans_le hr
  have hB := U.B_pos s
  have h := (U.B_ratios hs hr).2
  have h₁ := pow_le_pow_left₀ (div_nonneg (U.B_pos r).le hB.le) h 2
  rw [Real.sq_sqrt (div_nonneg hr₀.le hs₀.le),div_pow,div_le_div_iff₀ (by positivity) hs₀] at h₁
  have h₂ : U.S.B r^2*(r*t) ≤ r*U.S.B s^2 := by rwa [← ht]
  change U.S.B r^2*t ≤ U.S.B s^2
  exact le_of_mul_le_mul_left (by linarith) hr₀

/-- The cost of an old connection, in units `U.b s`. It depends on the parameter u, so it is
named here: later u grows with the number of panels. -/
def linkCost (κ : Const) (D C u : ℝ) (k : ℕ) : ℝ :=
  2*κ.C*(1+16*D)^κ.m+exitError κ D C u k

/-- The range of an old connection, in units W_s. -/
def stepRange (κ : Const) (D C u : ℝ) (k : ℕ) : ℝ :=
  2*κ.C*(linkCost κ D C u k+2*(exitError κ D C u k+3))

/-- The cost of the pieces of a panel step, in units `U.b s`; V bounds the velocity. -/
def stepCost (κ : Const) (D C u : ℝ) (k : ℕ) : ℝ :=
  κ.V+2*linkCost κ D C u k+1

/-- An old connection near its start, over at least an eighth of the panel. -/
theorem old_link {D C u ε : ℝ} {k : ℕ}
    (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k) (hε : ε ∈ Ioo (0:ℝ) (1/4)) :
    ∃ A ρ : ℝ, A = linkCost κ D C u k ∧ ρ = stepRange κ D C u k ∧ 0 < A ∧ 0 < ρ ∧
      Ev κ fun U s => ∀ (a y : ℝ) (X : AxisZ), Cutting X →
      U.Comparison ε C k a s y u X → ∀ t h : ℝ, a ≤ t → t+h ≤ a+s → s/8 ≤ h →
        ∀ i j : ℤ, |(i:ℝ)-y| ≤ D*U.S.W s → |(j:ℝ)-y| ≤ D*U.S.W s →
          Links t h U.v (A*U.b s) {i} {j} (siteWindow i (ρ*U.S.W s)) X := by
  have hE : 0 < exitError κ D C u k := exit_error_pos _ hD hu hC
  have hF₀ : 0 < κ.C := κ.C_pos
  refine ⟨2*κ.C*(1+16*D)^κ.m+exitError κ D C u k,
    2*κ.C*(2*κ.C*(1+16*D)^κ.m+exitError κ D C u k+2*(exitError κ D C u k+3)),
    rfl,rfl,by positivity,by positivity,?_⟩
  filter_upwards [connect hD hu hC hk hε,cheap_range] with ⟨U,s⟩ h₁ h₂
  dsimp only at h₁ h₂ ⊢
  intro a y X cut hc t h ha hb hh i j hi hj _ hi' _ hj'
  obtain rfl := hi'
  obtain rfl := hj'
  have hd : time (before (t+h))-time (before t) = h := by
    change t+h-t = h
    ring
  obtain ⟨p,⟨hp,hp₁,hp₂⟩,hp₃⟩ := h₁ a y X hc (before t) (before (t+h)) (.inl rfl) (.inl rfl)
    ha hb (hh.trans_eq hd.symm) _ _ hi hj
  refine ⟨p,⟨hp,fun c hc' => ?_⟩,hp₁,hp₂,hp₃⟩
  have := h₂ ε C D u a y _ k X p hε hC hk hD hu cut hc hp.1 (by rw [hp.2.1]; exact ha)
    (by rw [hp.2.2]; exact hb) (by rw [hp₁]; exact hi) (by rw [hp₂]; exact hj)
    ((cost_le U).2 hp₃) c hc'
  rw [hp₁] at this
  exact this

/-- Both constants of a step, for a parameter u that grows with K. -/
theorem step_log (κ : Const) {D C : ℝ} {u : ℕ → ℝ} (hD : 0 ≤ D) (k : ℕ)
    (hu : ∀ K, 0 ≤ u K) (hu' : LogBound u) :
    LogBound (fun K => stepCost κ D C (u K) k) ∧
      LogBound fun K => stepRange κ D C (u K) k := by
  have hF := κ.C_pos
  have hc := LogBound.const
  have hE : LogBound fun K => exitError κ D C (u K) k :=
    error_log κ k (fun _ => hD) hu hu' (hc _)
  have hA : LogBound fun K => linkCost κ D C (u K) k := (hc _).add hE
  constructor
  · have h := ((hc κ.V).add (hA.add hA)).add (hc 1)
    refine h.mono fun K _ => ?_
    unfold stepCost
    linarith
  · have h₁ : LogBound fun K => linkCost κ D C (u K) k+2*(exitError κ D C (u K) k+3) := by
      refine ((hA.add (hE.add hE)).add (hc 6)).mono fun K _ => ?_
      linarith
    obtain ⟨m,c,hc₀,h⟩ := h₁
    refine ⟨m,2*κ.C*c,by positivity,fun K hK => ?_⟩
    have := mul_le_mul_of_nonneg_left (h K hK) (show 0 ≤ 2*κ.C by positivity)
    unfold stepRange
    linarith

/-- A power of log(2K) times W_s is a small part of W_r. -/
theorem bound_width {f : ℕ → ℝ} (h : LogBound f) (h₀ : ∀ K, 0 ≤ f K) {d : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1) {e : ℝ} (he : 0 < e) :
    ∀ᶠ K : ℕ in atTop, 0 < K ∧ ∀ (U : Units κ) (r : ℝ), κ.t₀ ≤ U.α*(d*r/K) →
      f K*U.S.W (d*r/K) ≤ e*U.S.W r := by
  have he' : 0 < min e 1 := lt_min he one_pos
  filter_upwards [bound_small (h.add (LogBound.const 1)) hd hd' he'] with K hK
  refine ⟨hK.1,fun U r hr => ?_⟩
  have hBs := (U.b_pos (d*r/K)).le
  have h₁ := hK.2 U r hr
  have hBr := (U.b_pos r).le
  have h₂ := mul_self_le_mul_self (mul_nonneg (by linarith [h₀ K]) hBs) h₁
  have h₃ : f K ≤ (f K+1)*(f K+1) := by nlinarith [h₀ K]
  have h₄ : min e 1*min e 1 ≤ e :=
    (mul_le_of_le_one_right he'.le (min_le_right _ _)).trans (min_le_left _ _)
  have h₅ := mul_le_mul_of_nonneg_right h₃ (mul_nonneg hBs hBs)
  have h₆ := mul_le_mul_of_nonneg_right h₄ (mul_nonneg hBr hBr)
  have h₇ : f K*(U.b (d*r/K)*U.b (d*r/K)) ≤ e*(U.b r*U.b r) := by linarith
  have h₈ := mul_le_mul_of_nonneg_left h₇ (sq_nonneg U.d)
  rw [U.W_b,U.W_b]
  linarith

/-- The width of a panel is small against that of the strip, after K. -/
theorem width_small {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (C : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ K : ℕ in atTop, 0 < K ∧ ∀ (U : Units κ) (r : ℝ), κ.t₀ ≤ U.α*(d*r/K) →
      C*U.S.W (d*r/K) ≤ e*U.S.W r := by
  filter_upwards [bound_width (LogBound.const |C|) (fun _ => abs_nonneg C) hd hd' he] with K hK
  exact ⟨hK.1,fun U r hr => (mul_le_mul_of_nonneg_right (le_abs_self C) (U.W_pos _).le).trans
    (hK.2 U r hr)⟩

/-- 4H² pieces suffice for a gain of H `U.b s` in a quarter of the panel. -/
theorem piece_gain (U : Units κ) {k : ℕ} {H s : ℝ} (hH : 0 ≤ H) (hk : 1 ≤ k)
    (hk' : 4*H^2 ≤ k) (hs : κ.t₀ ≤ U.α*(s/(4*k))) :
    H*U.b s ≤ k*U.b (s/(4*k)) := by
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  have ht : 0 < s/(4*k) := U.pos_of_ge hs
  have hs₀ : 0 < s := by
    have := mul_pos ht (by positivity : (0:ℝ) < 4*k)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have hle : s/(4*k) ≤ s := by
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact div_le_self hs₀.le (by linarith only [hk₁])
  have hb := U.b_pos (s/(4*k))
  have h := (U.b_ratios hs hle).2
  rw [show s/(s/(4*k)) = (2:ℝ)^2*k by field_simp; norm_num,
    Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num),div_le_iff₀ hb] at h
  have hq : 2*H ≤ Real.sqrt k := Real.le_sqrt_of_sq_le (by nlinarith only [hk'])
  have hr : Real.sqrt k*Real.sqrt k = k := Real.mul_self_sqrt hk₀.le
  have hq' : 2*H*Real.sqrt k ≤ k := by
    nlinarith only [mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg (k:ℝ)),hr]
  have h₁ := mul_le_mul_of_nonneg_left h hH
  have h₂ := mul_le_mul_of_nonneg_right hq' hb.le
  linarith only [h₁,h₂]

end TetrominoDeposition.Mix.Strip
