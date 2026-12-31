/-
Le Chen. L:mix-a71: the units of one fraction. Ages are sticky (α times
the physical time), and d times the cost of a path is measured in units A, the scale of the
age. The unit of space is A². The constants in `Const` do not depend on the fraction, and
"eventually" along the filter `big` means: for all units with these constants and all large
sticky ages. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Shells.Interior.ExitAllowance
public import TetrominoDeposition.Shells.LinesTarget
import TetrominoDeposition.Shells.Variables.Instant
import TetrominoDeposition.Shells.Diameter.SpliceCut
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Strip

open Cell (AxisZ Tag)
open Shells

/-- Constants common to all fractions. -/
structure Const where
  t₀ : ℝ
  a : ℝ
  R : ℝ
  C : ℝ
  V : ℝ
  m : ℕ
  t₀_ge : 1 ≤ t₀
  a_pos : 0 < a
  R_ge : 1 ≤ R
  C_ge : 1 ≤ C
  V_ge : 0 ≤ V

/-- The units of one fraction: the scale A of a sticky age, the shape Φ of the least cost in units
of d times a launch, and the speed q of the cone. -/
structure Units (κ : Const) where
  α : ℝ
  d : ℝ
  v : ℝ
  q : ℝ
  A : ℝ → ℝ
  Φ : ℝ → ℝ → ℝ
  α_pos : 0 < α
  α_le : α ≤ 1
  d_pos : 0 < d
  d_le : d ≤ 1
  q_pos : 0 < q
  v_abs : |v| ≤ κ.V
  one_le : ∀ t, 1 ≤ A t
  mono : Monotone A
  ratios : ∀ s t, κ.t₀ ≤ s → s ≤ t →
    (t / s) ^ κ.a / κ.R ≤ A t / A s ∧ A t / A s ≤ Real.sqrt (t / s)
  cone : ∀ t, κ.t₀ ≤ t → A t ^ 2 ≤ κ.R * (t / κ.t₀) ^ (-κ.a) * (q * t)
  nonneg : ∀ h x, 0 ≤ h → 0 ≤ Φ h x
  decreasing : ∀ h t x, 0 ≤ h → h ≤ t → Φ t x ≤ Φ h x
  linear : ∀ t, κ.t₀ ≤ t → ∀ x, A t ^ 2 ≤ |x| → A t * (|x| / A t ^ 2) / κ.C ≤ Φ t x
  polynomial : ∀ t, κ.t₀ ≤ t → ∀ x, |x| ≤ q * t → Φ t x ≤ κ.C * A t * (1 + |x| / A t ^ 2) ^ κ.m

variable {κ : Const}

namespace Const

lemma t₀_pos (κ : Const) : 0 < κ.t₀ := zero_lt_one.trans_le κ.t₀_ge
lemma R_pos (κ : Const) : 0 < κ.R := zero_lt_one.trans_le κ.R_ge
lemma C_pos (κ : Const) : 0 < κ.C := zero_lt_one.trans_le κ.C_ge

end Const

namespace Units

variable (U : Units κ)

/-- The scale as a function of the physical duration, in the form of the library: B is A and the
width W is B². Only the lemmas of the library about widths are used with it. -/
def S : Variables.Scales := ⟨fun s => U.A (U.α * s),κ.t₀,κ.a,1,κ.R⟩

/-- The unit of cost at a physical duration, in launches. -/
def b (s : ℝ) : ℝ := U.S.B s / U.d

/-- The cost of a path in the units of the scale. -/
def cost (p : History) : ℝ := U.d * p.cost U.v

lemma one_le_B (s : ℝ) : 1 ≤ U.S.B s := U.one_le _
lemma B_pos (s : ℝ) : 0 < U.S.B s := zero_lt_one.trans_le (U.one_le_B s)
lemma one_le_W (s : ℝ) : 1 ≤ U.S.W s := one_le_pow₀ (U.one_le_B s)
lemma W_pos (s : ℝ) : 0 < U.S.W s := zero_lt_one.trans_le (U.one_le_W s)
lemma W_eq (s : ℝ) : U.S.W s = U.S.B s * U.S.B s := sq _

lemma B_mono : Monotone U.S.B := fun _ _ h => U.mono (mul_le_mul_of_nonneg_left h U.α_pos.le)
lemma W_mono : Monotone U.S.W := fun _ _ h => pow_le_pow_left₀ (U.B_pos _).le (U.B_mono h) 2

lemma B_ratios {s t : ℝ} (hs : κ.t₀ ≤ U.α * s) (h : s ≤ t) :
    (t / s) ^ κ.a / κ.R ≤ U.S.B t / U.S.B s ∧ U.S.B t / U.S.B s ≤ Real.sqrt (t / s) := by
  have := U.ratios _ _ hs (mul_le_mul_of_nonneg_left h U.α_pos.le)
  rwa [mul_div_mul_left _ _ U.α_pos.ne'] at this

lemma one_le_b (s : ℝ) : 1 ≤ U.b s := by
  rw [b,one_le_div₀ U.d_pos]
  exact U.d_le.trans (U.one_le_B s)
lemma b_pos (s : ℝ) : 0 < U.b s := zero_lt_one.trans_le (U.one_le_b s)
lemma b_eq (s : ℝ) : U.d * U.b s = U.S.B s := mul_div_cancel₀ _ U.d_pos.ne'
lemma b_mono : Monotone U.b := fun _ _ h => div_le_div_of_nonneg_right (U.B_mono h) U.d_pos.le
lemma b_div (s t : ℝ) : U.b t / U.b s = U.S.B t / U.S.B s :=
  div_div_div_cancel_right₀ U.d_pos.ne' _ _

lemma b_ratios {s t : ℝ} (hs : κ.t₀ ≤ U.α * s) (h : s ≤ t) :
    (t / s) ^ κ.a / κ.R ≤ U.b t / U.b s ∧ U.b t / U.b s ≤ Real.sqrt (t / s) := by
  rw [b_div]
  exact U.B_ratios hs h

lemma b_lower {s t : ℝ} (hs : κ.t₀ ≤ U.α * s) (h : s ≤ t) :
    (t / s) ^ κ.a * U.b s ≤ κ.R * U.b t := by
  have := (U.b_ratios hs h).1
  rw [div_le_div_iff₀ κ.R_pos (U.b_pos s)] at this
  linarith

lemma W_b (s : ℝ) : U.S.W s = U.d^2 * (U.b s * U.b s) := by
  rw [W_eq,← b_eq]
  ring

lemma pos_of_ge {s : ℝ} (hs : κ.t₀ ≤ U.α * s) : 0 < s :=
  pos_of_mul_pos_right (κ.t₀_pos.trans_le hs) U.α_pos.le

lemma shape_low {s : ℝ} (hs : κ.t₀ ≤ U.α * s) (x : ℝ) (hx : U.S.W s ≤ |x|) :
    U.S.B s * (|x| / U.S.W s) / κ.C ≤ U.Φ (U.α * s) x := U.linear _ hs x hx

lemma shape_high {s : ℝ} (hs : κ.t₀ ≤ U.α * s) (x : ℝ) (hx : |x| ≤ U.q * (U.α * s)) :
    U.Φ (U.α * s) x ≤ κ.C * U.S.B s * (1 + |x| / U.S.W s) ^ κ.m := U.polynomial _ hs x hx

/-- The logarithmic budget of the cost comparison in a slab of physical length T. -/
def allowance (T y u h : ℝ) (i j : ℤ) : ℝ :=
  u + Real.log (2 + U.α * T / max 1 h) +
    Real.log (2 + min |(i:ℝ) - y| |(j:ℝ) - y| / U.S.W T)

/-- Both bounds of L:mix-cost for all pairs of layers in the slab [a, a + T]. -/
def Comparison (ε C : ℝ) (k : ℕ) (a T y u : ℝ) (X : AxisZ) : Prop :=
  ∀ c e, IsLayer none c → IsLayer none e → a ≤ time c → time e ≤ a + T → time c < time e →
    ∀ i j : ℤ,
      let h := U.α * (time e - time c)
      let z := (j:ℝ) - i
      let V := U.allowance T y u h i j
      (∀ p, Endpoints X none c e i j p → (1 - ε) * U.Φ h z - C * U.A h * V ^ k ≤ U.cost p) ∧
      (|z| ≤ U.q * h → C * V ^ k ≤ h → ∃ p, Endpoints X none c e i j p ∧
        U.cost p ≤ (1 + ε) * U.Φ h z + C * U.A h * V ^ k)

lemma cost_eq (p : History) : U.cost p = U.d * p.cost U.v := rfl

lemma cost_split {X : AxisZ} {p : History} {c : Layer} (hX : Cutting X) (hp : p.Valid X none)
    (hc : p.On none c) :
    U.cost p = U.cost (p.restrict p.first c) + U.cost (p.restrict c p.last) := by
  have hr := Diameter.splice_reward_cut hX hp hc
  simp only [Units.cost,History.cost,hr,Int.cast_add,History.duration,History.restrict]
  ring

/-- A path at one time is short and costs little. -/
lemma instant {X : AxisZ} {p : History} (hp : p.Valid X none) (h : time p.first = time p.last) :
    |(p.finish:ℝ) - p.start| ≤ 2 ∧ |U.cost p| ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := Variables.instant hp h U.v
  refine ⟨h₁,?_⟩
  rw [Units.cost,abs_mul,abs_of_pos U.d_pos]
  exact (mul_le_of_le_one_left (abs_nonneg _) U.d_le).trans h₂

end Units

/-- Large sticky ages, uniformly in the units. -/
def big (κ : Const) : Filter (Units κ × ℝ) := comap (fun p => p.1.α * p.2) atTop

lemma big_of {P : ℝ → Prop} (h : ∀ᶠ t in atTop, P t) : ∀ᶠ p in big κ, P (p.1.α * p.2) :=
  tendsto_comap.eventually h

lemma big_ge (c : ℝ) : ∀ᶠ p in big κ, c ≤ p.1.α * p.2 := big_of (eventually_ge_atTop c)

/-- For all units with the constants κ and all large sticky ages. -/
abbrev Ev (κ : Const) (P : Units κ → ℝ → Prop) : Prop := ∀ᶠ p in big κ, P p.1 p.2

/-- An event along `big` holds from one sticky age on for all units. -/
lemma big_iff {P : Units κ → ℝ → Prop} : (∀ᶠ p in big κ, P p.1 p.2) ↔
    ∃ t₁, ∀ (U : Units κ) (s : ℝ), t₁ ≤ U.α * s → P U s := by
  rw [big,eventually_comap,eventually_atTop]
  constructor
  · rintro ⟨t₁,h⟩
    exact ⟨t₁,fun U s hs => h _ hs (U,s) rfl⟩
  · rintro ⟨t₁,h⟩
    exact ⟨t₁,fun t ht p hp => h p.1 p.2 (hp ▸ ht)⟩

/-- The physical duration is at least the sticky one. -/
lemma ev_ge {c : ℝ} (hc : 0 ≤ c) : ∀ᶠ p in big κ, c ≤ p.2 := by
  filter_upwards [big_ge (c + 1)] with p hp
  have h := p.1.α_pos
  have h' := p.1.α_le
  have hs : 0 ≤ p.2 := by
    by_contra! hs
    have := mul_neg_of_pos_of_neg h hs
    linarith
  have := mul_le_of_le_one_left hs h'
  linarith

lemma ev_pos : ∀ᶠ p in big κ, 0 < p.2 := by
  filter_upwards [ev_ge (κ := κ) zero_le_one] with p hp
  exact zero_lt_one.trans_le hp

lemma ev_one : ∀ᶠ p in big κ, 1 ≤ p.1.b p.2 := .of_forall fun p => p.1.one_le_b p.2

lemma ev_width : ∀ᶠ p in big κ, 1 ≤ p.1.S.W p.2 := .of_forall fun p => p.1.one_le_W p.2

/-- An event along `big` at s holds at all longer durations too. -/
lemma ev_up {Q : Units κ × ℝ → Prop} (h : ∀ᶠ p in big κ, Q p) :
    ∀ᶠ p in big κ, ∀ T : ℝ, p.2 ≤ T → Q (p.1,T) := by
  obtain ⟨t₁,h⟩ := (big_iff (P := fun U s => Q (U,s))).1 h
  filter_upwards [big_ge t₁] with p hp T hT
  exact h p.1 T (hp.trans (mul_le_mul_of_nonneg_left hT p.1.α_pos.le))

lemma big_div {n : ℝ} (hn : 0 < n) :
    Tendsto (fun p : Units κ × ℝ => (p.1,p.2 / n)) (big κ) (big κ) := by
  rw [big,tendsto_comap_iff]
  have : (fun p : Units κ × ℝ => p.1.α * p.2) ∘ (fun p : Units κ × ℝ => (p.1,p.2 / n)) =
      (fun t => t / n) ∘ fun p : Units κ × ℝ => p.1.α * p.2 := by
    funext p
    exact (mul_div_assoc _ _ _).symm
  rw [this]
  exact (tendsto_id.atTop_div_const hn).comp tendsto_comap

/-- The scale is eventually above any number. -/
lemma big_grows (c : ℝ) : ∀ᶠ p in big κ, c ≤ p.1.S.B p.2 := by
  have h := (tendsto_rpow_atTop κ.a_pos).comp (tendsto_id.atTop_div_const κ.t₀_pos)
  filter_upwards [big_ge κ.t₀,big_of (h.eventually (eventually_ge_atTop (c * κ.R)))]
    with ⟨U,s⟩ hs h
  have h1 := (U.ratios κ.t₀ _ le_rfl hs).1
  have h2 := U.one_le κ.t₀
  have h3 := U.one_le (U.α * s)
  have h4 : c ≤ (U.α * s / κ.t₀) ^ κ.a / κ.R := (le_div_iff₀ κ.R_pos).2 h
  exact h4.trans (h1.trans (div_le_self (zero_le_one.trans h3) h2))

/-- Boxes of the scale are inside the cone. -/
lemma big_cone (D : ℝ) {n : ℝ} (hn : 0 < n) :
    ∀ᶠ p in big κ, D * p.1.S.W p.2 ≤ p.1.q * (p.1.α * (p.2 / n)) := by
  have h := (tendsto_rpow_neg_atTop κ.a_pos).comp (tendsto_id.atTop_div_const κ.t₀_pos)
  have h' : ∀ᶠ t : ℝ in atTop, (|D| + 1) * κ.R * n * (t / κ.t₀) ^ (-κ.a) ≤ 1 := by
    have := h.const_mul ((|D| + 1) * κ.R * n)
    rw [mul_zero] at this
    exact this.eventually_le_const zero_lt_one
  filter_upwards [big_ge κ.t₀,big_of h'] with ⟨U,s⟩ hs h
  have h1 := U.cone _ hs
  have ht : 0 < U.α * s := κ.t₀_pos.trans_le hs
  have hR := κ.R_pos
  have hq := U.q_pos
  change D * U.A (U.α * s) ^ 2 ≤ U.q * (U.α * (s / n))
  have h2 : D * U.A (U.α * s) ^ 2 ≤ (|D| + 1) * U.A (U.α * s) ^ 2 :=
    mul_le_mul_of_nonneg_right ((le_abs_self D).trans (by linarith)) (sq_nonneg _)
  refine h2.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_)
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ hn]
  calc _ = (|D| + 1) * κ.R * n * (U.α * s / κ.t₀) ^ (-κ.a) * (U.q * (U.α * s)) := by ring
    _ ≤ 1 * (U.q * (U.α * s)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := one_mul _

/-- The error of the cost comparison in a box of radius D, in units B(T). -/
def exitError (κ : Const) (D C u : ℝ) (k : ℕ) : ℝ :=
  C * (u + Real.log (2 + κ.t₀) + Real.log (2 + D) + (k:ℝ) / κ.a) ^ k * κ.R

lemma exit_error_pos {D C u : ℝ} (k : ℕ) (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C) :
    0 < exitError κ D C u k := by
  have := κ.a_pos
  have := κ.R_pos
  have := κ.t₀_ge
  have := Real.log_nonneg (show 1 ≤ 2 + D by linarith)
  have := Real.log_nonneg (show 1 ≤ 2 + κ.t₀ by linarith)
  unfold exitError
  positivity

lemma allowance_nonneg (U : Units κ) {T y u h : ℝ} (hT : 0 ≤ T) (hu : 1 ≤ u) (i j : ℤ) :
    0 ≤ U.allowance T y u h i j := by
  have hW := U.W_pos T
  have h1 : 0 ≤ U.α * T / max 1 h :=
    div_nonneg (mul_nonneg U.α_pos.le hT) (zero_le_one.trans (le_max_left _ _))
  have h2 : 0 ≤ min |(i:ℝ) - y| |(j:ℝ) - y| / U.S.W T := by positivity
  have := Real.log_nonneg (show 1 ≤ 2 + U.α * T / max 1 h by linarith)
  have := Real.log_nonneg (show 1 ≤ 2 + min |(i:ℝ) - y| |(j:ℝ) - y| / U.S.W T by linarith)
  unfold Units.allowance
  linarith

lemma exit_allowance (U : Units κ) {D C u T y h : ℝ} {k : ℕ} (hD : 0 < D) (hu : 1 ≤ u)
    (hC : 1 ≤ C) (hk : 1 ≤ k) (hT : κ.t₀ ≤ U.α * T) (hh : h ≤ U.α * T) {i j : ℤ}
    (hi : min |(i:ℝ) - y| |(j:ℝ) - y| ≤ D * U.S.W T) :
    C * U.A h * (U.allowance T y u h i j) ^ k ≤ exitError κ D C u k * U.S.B T := by
  have hT₀ := U.pos_of_ge hT
  have hW := U.W_pos T
  have hR := κ.R_pos
  have h1 := Real.log_nonneg (show 1 ≤ 2 + D by linarith)
  have h2 := Real.log_nonneg (show 1 ≤ 2 + κ.t₀ by linarith [κ.t₀_ge])
  let L := u + Real.log (2 + κ.t₀) + Real.log (2 + D)
  have hL : 0 ≤ L := by unfold L; positivity
  let g := max κ.t₀ h
  have hg : g ≤ U.α * T := max_le hT hh
  have hg₀ : 0 < g := lt_max_of_lt_left κ.t₀_pos
  have hs : 1 ≤ U.α * T / g := (one_le_div hg₀).2 hg
  have hV : U.allowance T y u h i j ≤ L + Real.log (U.α * T / g) := by
    have h3 := Shells.Interior.exit_log (S := ⟨fun _ => 0,κ.t₀,0,0,0⟩) κ.t₀_ge hT hh
    have h4 := Real.log_le_log (show 0 < 2 + min |(i:ℝ) - y| |(j:ℝ) - y| / U.S.W T by positivity)
      (add_le_add_right ((div_le_iff₀ hW).2 hi) 2)
    unfold Units.allowance L
    linarith only [h3,h4]
  have hpow := Shells.Interior.exit_log_pow κ.a_pos hk hL hs
    (allowance_nonneg U hT₀.le hu i j) hV
  have hA : U.A h ≤ U.A g := U.mono (le_max_right _ _)
  have hAg := zero_lt_one.trans_le (U.one_le g)
  have hr := (div_le_iff₀ hR).1 (U.ratios g _ (le_max_left _ _) hg).1
  have h5 : (0:ℝ) ≤ (L + (k:ℝ) / κ.a) ^ k := by
    have := κ.a_pos
    positivity
  have hV₀ := allowance_nonneg U hT₀.le hu (y := y) (h := h) i j
  calc C * U.A h * (U.allowance T y u h i j) ^ k
      ≤ C * U.A g * ((L + (k:ℝ) / κ.a) ^ k * (U.α * T / g) ^ κ.a) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA (zero_le_one.trans hC)) hpow
          (pow_nonneg hV₀ k) (by positivity)
    _ ≤ C * U.A g * ((L + (k:ℝ) / κ.a) ^ k * (U.S.B T / U.A g * κ.R)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr h5) (by positivity)
    _ = _ := by
        change _ = C * (L + (k:ℝ) / κ.a) ^ k * κ.R * U.S.B T
        field_simp

end TetrominoDeposition.Mix.Strip
