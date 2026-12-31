/-
Le Chen. L:mix-a49, the descent. From the whole path the lengths go down by the factor J to
the interval from a to b, and the displacement stays below G V^k A². The last step has a ratio
between 1 and J, and gives the larger constant G₂. Then the cost follows from the bounds on
this interval. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NestedDescent
public import TetrominoDeposition.Mix.NestedChoice
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Nested

open Ages (Diagram)
open Cell (AxisZ)
open Shells Shells.Variables

variable {S : Type*} [MeasurableSpace S]

/-- All the inputs of the descent for one path and its part from a to b. The numbers H, G and G₂ are
the bounds for the fast steps, for the whole descent and after the last step. -/
structure Run (X : Diagram S) (Y : AxisZ) (plain : Bool) (o : ZeroOption) (p : History)
    (a b : Layer) (A : ℝ → ℝ) (qs lam ε M f γ W r N K B₀ C t₁ κ D Z J c H G G₂ : ℝ) (m k : ℕ) :
    Prop where
  con : Constants X lam qs ε M f γ W B₀ C t₁ κ D K m k
  cut : Cutting Y
  valid : p.Valid Y o
  core : Core p o a b
  r_pos : 0 < r
  Z_one : 1 ≤ Z
  J_one : 1 < J
  eps : ε ≤ 1 / (40 * J)
  c_one : 1 ≤ c
  H_eq : H = 15 * C * M * J * (2 * D * (1 + K)) ^ k
  G_eq : G = K + 3 * (c * (1 + H) ^ 2)
  G₂_eq : G₂ = 3 / 2 * (B₀ * G + c * (1 + H) ^ 2)
  absorb : ∀ H v y : ℝ, 0 ≤ H → 1 ≤ v → 0 ≤ y →
    H * (v + Real.log (2 + y)) ^ k ≤ y / 4 + c * (1 + H) ^ 2 * v ^ k
  small : (J ^ κ) ^ k ≤ 3 / 2
  long : ∀ T, ageBetween X a b ≤ T → T ≤ ageBetween X p.first p.last →
    t₁ ≤ T ∧ IsScale X T (A T) ∧ B₀ * (A T ^ 2 / T) < qs
  pair : ∀ h T, ageBetween X a b ≤ h → h ≤ T → T ≤ ageBetween X p.first p.last → T ≤ J * h →
    A T ≤ J * A h ∧ h / T * (A T / A h) ^ 2 ≤ 1 ∧
      (T = J * h → B₀ * (h / T * (A T / A h) ^ 2) ≤ 1 / 4)
  stage : ∀ d e, Around p o a b d e →
    spread p d e (A (ageBetween X d e)) ≤ G₂ * shellAllowance κ Z r (ageBetween X d e) ^ k →
      Stage X Y plain o p d e (A (ageBetween X d e)) qs lam ε M f γ W (ageBetween X d e) r
        (shellAllowance κ Z r (ageBetween X d e)) N K B₀ t₁ κ k

namespace Run

variable {X : Diagram S} {Y : AxisZ} {plain : Bool} {o : ZeroOption} {p : History}
  {a b d e d' e' : Layer} {A : ℝ → ℝ}
  {qs lam ε M f γ W r N K B₀ C t₁ κ D Z J c H G G₂ : ℝ} {m k : ℕ}

lemma H_nonneg (u : Run X Y plain o p a b A qs lam ε M f γ W r N K B₀ C t₁ κ D Z J c H G G₂ m k) :
    0 ≤ H := by
  have h₁ := u.con.C; have h₂ := u.con.M; have h₃ := u.J_one; have h₄ := u.con.D; have h₅ := u.con.K
  rw [u.H_eq]; positivity

lemma extra (u : Run X Y plain o p a b A qs lam ε M f γ W r N K B₀ C t₁ κ D Z J c H G G₂ m k) :
    0 ≤ c * (1 + H) ^ 2 := by
  have := u.c_one; positivity

lemma G_le (u : Run X Y plain o p a b A qs lam ε M f γ W r N K B₀ C t₁ κ D Z J c H G G₂ m k) :
    K ≤ G ∧ G ≤ G₂ := by
  have h := u.extra
  have h₁ := u.con.K
  have h₂ : K ≤ G := by rw [u.G_eq]; linarith
  refine ⟨h₂, ?_⟩
  rw [u.G₂_eq]
  nlinarith [u.con.B₀]

lemma age_le (h₁ : d ≤ d') (h₂ : e' ≤ e) : ageBetween X d' e' ≤ ageBetween X d e := by
  have hα := X.pos.le
  unfold ageBetween
  exact mul_le_mul_of_nonneg_left (sub_le_sub (time_mono h₂) (time_mono h₁)) hα

lemma le_whole (h : Around p o a b d e) :
    ageBetween X d e ≤ ageBetween X p.first p.last :=
  age_le h.left.2.1 h.right.2.2

/-- One step, with the factor θ for a slow interval. -/
lemma step (u : Run X Y plain o p a b A qs lam ε M f γ W r N K B₀ C t₁ κ D Z J c H G G₂ m k)
    (h : Around p o a b d e) (h' : Around p o a b d' e') (h₁ : d ≤ d') (h₂ : e' ≤ e)
    (hJ : ageBetween X d e ≤ J * ageBetween X d' e') {θ : ℝ} (hθ : 1 / 4 ≤ θ)
    (hslow : B₀ * (ageBetween X d' e' / ageBetween X d e *
      (A (ageBetween X d e) / A (ageBetween X d' e')) ^ 2) ≤ θ)
    (hd : spread p d e (A (ageBetween X d e)) ≤
      G * shellAllowance κ Z r (ageBetween X d e) ^ k) :
    spread p d' e' (A (ageBetween X d' e')) ≤
      3 / 2 * (θ * G + c * (1 + H) ^ 2) * shellAllowance κ Z r (ageBetween X d' e') ^ k := by
  have hT := le_whole (X := X) h
  have hhT := age_le (X := X) h₁ h₂
  have hh := age_le (X := X) h'.lo h'.hi
  have hT' := u.long _ (hh.trans hhT) hT
  have hh' := u.long _ hh (hhT.trans hT)
  have ht₁ := u.con.t₁
  have hv := budget_one u.con.κ.le u.Z_one u.r_pos (by linarith [hT'.1] : 0 < ageBetween X d e)
  have hv' := budget_one u.con.κ.le u.Z_one u.r_pos (by linarith [hh'.1] : 0 < ageBetween X d' e')
  have hG : 0 ≤ G := by linarith [u.G_le.1, u.con.K]
  have hvk : 0 ≤ shellAllowance κ Z r (ageBetween X d e) ^ k := by positivity
  have s := u.stage d e h (hd.trans (mul_le_mul_of_nonneg_right u.G_le.2 hvk))
  have hstep := step_down u.con u.cut u.valid s u.J_one.le u.J_one.le u.eps h'.left h'.right h₁
    (h'.le u.core) h₂ rfl hh'.1 hJ hh'.2.1 (u.pair _ _ hh hhT hT hJ).1 hh'.2.2
  have hy := spread_nonneg p d e (A (ageBetween X d e))
  refine step_bound (H := H)
    (u := (shellAllowance κ Z r (ageBetween X d e) +
      Real.log (2 + spread p d e (A (ageBetween X d e)))) ^ k)
    hθ hy (by linarith) hG u.H_nonneg (by linarith [u.c_one]) ?_
    (u.absorb H _ _ u.H_nonneg hv hy) hd ?_
  · refine hstep.imp (fun g => g.trans (mul_le_mul_of_nonneg_right hslow hy)) fun g =>
      g.trans_eq ?_
    unfold toll
    rw [u.H_eq, mul_pow]; ring
  · have h3 := budget_step u.con.κ.le u.Z_one u.r_pos (by linarith [hh'.1]) hhT u.J_one.le hJ
    calc _ ≤ (J ^ κ * shellAllowance κ Z r (ageBetween X d' e')) ^ k :=
          pow_le_pow_left₀ (by linarith) h3 k
      _ = (J ^ κ) ^ k * shellAllowance κ Z r (ageBetween X d' e') ^ k := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right u.small (by positivity)

/-- The lengths T₀ / J^i. -/
lemma lengths (u : Run X Y plain o p a b A qs lam ε M f γ W r N K B₀ C t₁ κ D Z J c H G G₂ m k)
    (h₀ : spread p p.first p.last (A (ageBetween X p.first p.last)) ≤
      K * shellAllowance κ Z r (ageBetween X p.first p.last) ^ k) (i : ℕ) :
    J ^ i * ageBetween X a b ≤ ageBetween X p.first p.last → ∃ d e, Around p o a b d e ∧
      ageBetween X p.first p.last = J ^ i * ageBetween X d e ∧
      spread p d e (A (ageBetween X d e)) ≤ G * shellAllowance κ Z r (ageBetween X d e) ^ k := by
  have hJ0 : 0 < J := by linarith [u.J_one]
  have hf := u.core.full u.valid
  have hT := u.long _ le_rfl (le_whole ⟨u.core.left, u.core.right, le_rfl, le_rfl⟩)
  have hT0 : 0 < ageBetween X a b := by linarith [hT.1, u.con.t₁]
  induction i with
  | zero =>
    intro _
    refine ⟨_, _, hf, by simp, h₀.trans (mul_le_mul_of_nonneg_right u.G_le.1 ?_)⟩
    have : 0 ≤ shellAllowance κ Z r (ageBetween X p.first p.last) :=
      zero_le_one.trans (budget_one u.con.κ.le u.Z_one u.r_pos
        (hT0.trans_le (age_le hf.lo hf.hi)))
    positivity
  | succ i ih =>
    intro hi
    have hi' : J ^ i * ageBetween X a b ≤ ageBetween X p.first p.last := le_trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ u.J_one.le (Nat.le_succ i)) hT0.le) hi
    obtain ⟨d, e, h, hlen, hs⟩ := ih hi'
    have hα := X.pos
    have hlo : ageBetween X a b ≤ ageBetween X d e / J := by
      rw [le_div_iff₀ hJ0]
      refine le_of_mul_le_mul_left ?_ (pow_pos hJ0 i)
      rw [← hlen]
      exact (le_of_eq (by ring)).trans hi
    have hde : 0 < ageBetween X d e := hT0.trans_le (age_le h.lo h.hi)
    obtain ⟨d', e', h', h₁, h₂, ht⟩ := h.inside u.core (t := ageBetween X d e / J / X.α)
      (by rw [le_div_iff₀ hα]; unfold elapsed; unfold ageBetween at hlo ⊢; linarith)
      (by
        rw [div_le_iff₀ hα]
        have : ageBetween X d e / J ≤ ageBetween X d e := div_le_self hde.le u.J_one.le
        unfold elapsed
        calc _ ≤ _ := this
          _ = _ := by unfold ageBetween; ring)
    have hlen' : ageBetween X d' e' = ageBetween X d e / J := by
      rw [eq_div_iff hα.ne'] at ht
      rw [← ht]; unfold ageBetween elapsed; ring
    have hJe : ageBetween X d e = J * ageBetween X d' e' := by rw [hlen']; field_simp
    have hq := (u.pair _ _ (age_le h'.lo h'.hi) (age_le h₁ h₂) (le_whole h) hJe.le).2.2 hJe
    refine ⟨d', e', h', by rw [hlen, hJe]; ring, (u.step h h' h₁ h₂ hJe.le le_rfl hq hs).trans
      (mul_le_mul_of_nonneg_right ?_ ?_)⟩
    · have h₁ := u.con.K
      have h₂ := u.extra
      have h₃ := u.G_eq
      linarith
    · have : 0 ≤ shellAllowance κ Z r (ageBetween X d' e') :=
        zero_le_one.trans (budget_one u.con.κ.le u.Z_one u.r_pos
          (hT0.trans_le (age_le h'.lo h'.hi)))
      positivity

/-- **The displacement** on the interval from a to b. -/
theorem displacement
    (u : Run X Y plain o p a b A qs lam ε M f γ W r N K B₀ C t₁ κ D Z J c H G G₂ m k)
    (h₀ : spread p p.first p.last (A (ageBetween X p.first p.last)) ≤
      K * shellAllowance κ Z r (ageBetween X p.first p.last) ^ k) :
    spread p a b (A (ageBetween X a b)) ≤ G₂ * shellAllowance κ Z r (ageBetween X a b) ^ k := by
  have hself : Around p o a b a b := ⟨u.core.left, u.core.right, le_rfl, le_rfl⟩
  have hle := le_whole (X := X) hself
  have hT0 : 0 < ageBetween X a b := by linarith [(u.long _ le_rfl hle).1, u.con.t₁]
  obtain ⟨i, h₁, h₂⟩ := exists_nat_pow_near ((one_le_div hT0).2 hle) u.J_one
  rw [le_div_iff₀ hT0] at h₁
  rw [div_lt_iff₀ hT0] at h₂
  obtain ⟨d, e, h, hlen, hs⟩ := u.lengths h₀ i h₁
  have hJ : ageBetween X d e ≤ J * ageBetween X a b := by
    refine le_of_mul_le_mul_left ?_ (pow_pos (by linarith [u.J_one] : 0 < J) i)
    rw [← hlen]
    exact h₂.le.trans_eq (by ring)
  have hB := u.con.B₀
  have hq := (u.pair _ _ le_rfl (age_le h.lo h.hi) (le_whole h) hJ).2.1
  rw [u.G₂_eq]
  exact u.step h hself h.lo h.hi hJ (by linarith)
    ((mul_le_mul_of_nonneg_left hq (by linarith)).trans_eq (mul_one B₀)) hs

/-- **The cost** on the interval from a to b. -/
theorem cost
    (u : Run X Y plain o p a b A qs lam ε M f γ W r N K B₀ C t₁ κ D Z J c H G G₂ m k)
    (hm : 1 ≤ m)
    (h : spread p a b (A (ageBetween X a b)) ≤
      G₂ * shellAllowance κ Z r (ageBetween X a b) ^ k) :
    |historyCost X (p.restrict a b)| ≤
      (2 * C * (1 + G₂) ^ m + M * (2 * D * (1 + K)) ^ k * (G₂ + 4 * c) + 1) *
        shellAllowance κ Z r (ageBetween X a b) ^ (k * m) * A (ageBetween X a b) := by
  have hself : Around p o a b a b := ⟨u.core.left, u.core.right, le_rfl, le_rfl⟩
  have s := u.stage a b hself h
  obtain ⟨hup, hlow⟩ := stage_bounds u.con u.cut u.valid s
  have hl := hlow a b u.core.left u.core.right le_rfl u.core.le le_rfl
  generalize hTe : ageBetween X a b = T at *
  have hT0 : 0 < T := by linarith [s.late, u.con.t₁]
  have hA : 0 < A T := lt_of_lt_of_le one_pos s.scale.1
  have hv := s.one_le
  have hM := u.con.M; have hC := u.con.C; have hD := u.con.D; have hK := u.con.K
  have hc := u.c_one
  have hG₂ : 0 ≤ G₂ := by linarith [u.G_le.1, u.G_le.2]
  let v := shellAllowance κ Z r T
  let y := spread p a b (A T)
  have hy : 0 ≤ y := spread_nonneg p a b (A T)
  have hvk : 1 ≤ v ^ k := one_le_pow₀ hv
  have hvm : v ^ k ≤ v ^ (k * m) := pow_le_pow_right₀ hv (Nat.le_mul_of_pos_right k hm)
  have hv1 : 1 ≤ v ^ (k * m) := hvk.trans hvm
  have hΦ := u.con.shape.nonneg T ((p.site b:ℝ) - p.site a) hT0.le
  have t₁ : (1 + ε) * costShape X lam T ((p.site b:ℝ) - p.site a) ≤
      2 * C * (1 + G₂) ^ m * v ^ (k * m) * A T := by
    have h1 := u.con.shape.high T (A T) _ s.late s.scale s.width s.slow
    have h2 : (1 + y) ^ m ≤ (1 + G₂) ^ m * v ^ (k * m) := by
      rw [pow_mul, ← mul_pow]
      refine pow_le_pow_left₀ (by linarith) ?_ m
      have : y ≤ G₂ * v ^ k := h
      linarith
    calc _ ≤ 2 * (C * A T * (1 + y) ^ m) :=
          mul_le_mul (by linarith [u.con.eps_le]) h1 hΦ two_pos.le
      _ ≤ 2 * (C * A T * ((1 + G₂) ^ m * v ^ (k * m))) := by gcongr
      _ = _ := by ring
  have t₂ : M * A T * toll D K v y ^ k ≤
      M * (2 * D * (1 + K)) ^ k * (G₂ + 4 * c) * v ^ (k * m) * A T := by
    have h1 := u.absorb 1 v y zero_le_one hv hy
    have h2 : (v + Real.log (2 + y)) ^ k ≤ (G₂ + 4 * c) * v ^ k := by
      have : y ≤ G₂ * v ^ k := h
      linarith
    calc M * A T * toll D K v y ^ k =
          M * A T * ((2 * D * (1 + K)) ^ k * (v + Real.log (2 + y)) ^ k) := by
          unfold toll; rw [mul_pow]
      _ ≤ M * A T * ((2 * D * (1 + K)) ^ k * ((G₂ + 4 * c) * v ^ (k * m))) := by
          have h3 : (v + Real.log (2 + y)) ^ k ≤ (G₂ + 4 * c) * v ^ (k * m) :=
            h2.trans (mul_le_mul_of_nonneg_left hvm (by linarith))
          gcongr
      _ = _ := by ring
  have t₃ : A T ≤ 1 * v ^ (k * m) * A T := by
    rw [one_mul]; exact le_mul_of_one_le_left hA.le hv1
  have t₄ : 0 ≤ 2 * C * (1 + G₂) ^ m * v ^ (k * m) * A T := by positivity
  have t₅ : 0 ≤ (1 - ε) * costShape X lam T ((p.site b:ℝ) - p.site a) :=
    mul_nonneg (by linarith [u.con.eps_le]) hΦ
  have e : (2 * C * (1 + G₂) ^ m + M * (2 * D * (1 + K)) ^ k * (G₂ + 4 * c) + 1) *
      v ^ (k * m) * A T = 2 * C * (1 + G₂) ^ m * v ^ (k * m) * A T +
        M * (2 * D * (1 + K)) ^ k * (G₂ + 4 * c) * v ^ (k * m) * A T +
          1 * v ^ (k * m) * A T := by ring
  change _ ≤ _ * v ^ (k * m) * A T
  rw [e, abs_le]
  constructor <;> linarith

end Run

end TetrominoDeposition.Mix.Nested
