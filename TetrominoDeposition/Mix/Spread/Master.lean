/-
Le Chen. L:mix-a52. The estimates of the family for the film of any diagram,
from the inputs of the unit. All constants and the first size M come before the diagram.
-/
module

public import TetrominoDeposition.Mix.Spread.Supply
public import TetrominoDeposition.Mix.Spread.Control
import TetrominoDeposition.Shells.Diameter.ControlScale
import TetrominoDeposition.Shells.Diameter.SeeMaximum
import TetrominoDeposition.Shells.Diameter.SeeWide
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Function Filter

namespace TetrominoDeposition.Mix.Spread

open Ages (Diagram)
open Cell (AxisZ)
open Cell.PhysicalScale (invScale)
open Shells Shells.Diameter
open Shells.Variables (Scales)
open Repeated (launchSpeed)

universe v

/-- The room for the constant of L:mix-a44, which grows with the radius of the list. -/
def room (E : Scales) (d : ℝ) : ℝ := min (eta E d / 2) (1/2)

/-- The constants of the inputs, common to all diagrams. -/
structure Common where
  E : Scales
  w : ℝ → ℝ
  phys : E.Physical w
  C : Choice
  t₁ : ℝ
  one : 1 ≤ t₁
  B : ℝ
  B_ge : 1 ≤ B
  g : ℕ
  k : ℕ
  n : ℕ

/-- The factor of all bounds. -/
def Common.factor (c : Common) : ℝ := 1 + 4 * (1 + 24 / c.C.p)

lemma Common.factor_ge (c : Common) : 1 ≤ c.factor := by
  have := div_nonneg (by norm_num : (0:ℝ) ≤ 24) c.C.p_pos.le
  unfold Common.factor
  linarith

/-- The size M is large for the exponents and the constants. -/
structure Common.Big (c : Common) (J d M : ℝ) : Prop where
  large : Large c.E c.C M d J
  three : 3 ≤ M
  sites : ((loss J + 1) * Real.log M + Real.log (2 + M) + Real.log (2 + M ^ J)) ^ c.k ≤
    M ^ (eta c.E d / 2)
  long : ((loss J + 1) * Real.log M + Real.log (2 + M) + Real.log (2 + M ^ J)) ^ c.n ≤
    M ^ (1/2 : ℝ)

lemma Common.big_eventually (c : Common) {J d : ℝ} (hJ : 1 ≤ J)
    (hd : d ∈ Ioo (0:ℝ) (min c.E.a (1/4))) : ∀ᶠ M : ℝ in atTop, c.Big J d M := by
  have hη := (power_pos c.phys hd).2.2.2.1
  have hA : 1 ≤ loss J := by unfold loss budget; linarith
  filter_upwards [large_eventually c.phys c.C hd hJ, eventually_ge_atTop 3,
    control_scale le_rfl hJ hA le_rfl (half_pos hη) c.k,
    control_scale le_rfl hJ hA le_rfl one_half_pos c.n] with M h1 h2 h3 h4
  have hM : 1 ≤ M := by linarith
  have h5 : 0 ≤ (loss J + 1) * Real.log M := mul_nonneg (by linarith) (Real.log_nonneg hM)
  have h6 : 0 ≤ Real.log (2 + M) := Real.log_nonneg (by linarith)
  have hp : 0 < M ^ J := Real.rpow_pos_of_pos (by linarith) _
  have h7 : 0 ≤ Real.log (2 + M ^ J) := Real.log_nonneg (by linarith)
  have h8 : Real.log (2 + M ^ J) ≤ Real.log (2 + M ^ J + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [one_mul] at h3 h4
  exact ⟨h1, h2, (pow_le_pow_left₀ (by linarith) (by linarith) _).trans h3,
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans h4⟩

/-- The estimates of the lemma for one diagram, one size M and one radius H. -/
def Bounds (c : Common) (J d M H : ℝ) {S : Type v} [MeasurableSpace S] (X : Diagram S) : Prop :=
  ∀ s A As : ℝ, c.t₁ ≤ s → M ≤ s → IsScale X (s * M) A → IsScale X s As →
    ∀ (a : ℝ) (m : ℕ) (l : Layout m), l.fits (M ^ J * A ^ 2) (H * A ^ 2) →
      Uniform (filmLaw X) (c.factor * M ^ (-meshExponent c.E d))
        (Hits a (s * M / X.α) (As / X.d) l) ∧
      Uniform (filmLaw X) (c.factor * M ^ (-meshExponent c.E d))
        (Wide a (s * M / X.α) (As / X.d) (M ^ (-meshExponent c.E d) * A ^ 2) l) ∧
      ∀ b ∈ Icc (before a) (after (a + s * M / X.α)), IsLayer none b →
        Uniform (filmLaw X) (c.factor * M ^ (-cutExponent c.E d))
          (WideAt a (s * M / X.α) (As / X.d) (M ^ d * As ^ 2) b l)

lemma moved_zero {m : ℕ} (l : Layout m) : moved 0 l = l := by
  cases l <;> simp [moved]

/-- **The master estimate.** -/
theorem master (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v}) (HO : UniformOrdinary.{v})
    (HQ : UniformPanels.{v}) (HG : UniformBoxGain.{v}) :
    ∃ c : Common, ∀ J d M H : ℝ, 1 ≤ J → d ∈ Ioo (0:ℝ) (min c.E.a (1/4)) → c.Big J d M →
      1 ≤ H → 2 * H ≤ M ^ J → c.B * (1 + 2 * H) ^ c.g ≤ M ^ room c.E d →
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), Bounds c J d M H X := by
  obtain ⟨t₀, a, b, R, ht₀, ha, hab, hb, hR, hst⟩ := PathCost.standing HS HP
  obtain ⟨E, hEa, hEb, hER, w₀, hE⟩ := exists_exps ha hab hb hR
  obtain ⟨t₂, B, k, n, g, ht₂, hB, hO⟩ := HO
  obtain ⟨K, C, tp, hK, hC, htp, hP⟩ := HQ
  obtain ⟨Z, p, tg, hZ, hp, htg, hG⟩ := HG (K + 4) (K + 5) (by linarith) (by linarith)
  let ch : Choice := {
    K := K, Z := Z, p := p, C := C, N := ⌈2 * Z⌉₊ + 1
    Z_ge := by linarith
    p_pos := hp
    N_pos := Nat.succ_pos _
    sep := by
      push_cast
      exact (Nat.le_ceil _).trans_lt (lt_add_one _) }
  refine ⟨⟨E, w₀, hE, ch, max (max t₀ t₂) (max tp tg),
    ht₀.trans ((le_max_left _ _).trans (le_max_left _ _)), B, hB, g, k, n⟩, ?_⟩
  intro J d M H hJ hd hM hH hHM hroom S _ X s A As hs hMs hA hAs a₁ m l hfit
  dsimp only at hd hroom hs ⊢
  have := X.prob
  have hα := X.pos
  obtain ⟨hs1, hs2⟩ := max_le_iff.1 hs
  obtain ⟨hs3, hs4⟩ := max_le_iff.1 hs1
  have hM3 := hM.three
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hs0 : 0 < s := hM0.trans_le hMs
  have hT0 : 0 < s * M := mul_pos hs0 hM0
  have hsT : s ≤ s * M := le_mul_of_one_le_right hs0.le hM1
  have hphys := (hst S X).physical
  have good : (spans X t₀ E w₀).Good := spans_good hphys hE hEa hEb hER
  let D := filmData X good
  -- the scale at every age from the first one on
  have scale : ∀ s, t₂ ≤ s → IsScale X s (invScale X.speed s) := fun s hs => by
    obtain ⟨A', hA'⟩ := (hO 1 le_rfl S X).1
    rw [PathCost.scale_eq (one_pos.trans_le (ht₂.trans hs)) (hA' s hs)]
    exact hA' s hs
  have eA := PathCost.scale_eq hT0 hA
  have eAs := PathCost.scale_eq hs0 hAs
  have eT : s / X.α * M = s * M / X.α := by ring
  let t := max (max t₀ t₂) (max tp tg)
  have ht0 : 0 < t := one_pos.trans_le (ht₀.trans ((le_max_left _ _).trans (le_max_left _ _)))
  have tt₁ : t₂ ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have tt₂ : tp ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have tt₃ : tg ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  let a₀ := -(s * M / X.α)
  have supplied : Supplied D ch (t / X.α) a₀ (s / X.α * M) := by
    intro F h1 h2 h3 h4 _ h5
    have h6 : F.u + F.m * F.t ≤ 0 := h5.trans_eq (by rw [eT]; exact neg_add_cancel _)
    exact ⟨film_tests good ht0 (fun s hs => scale s (tt₁.trans hs))
        (fun t A ht hA e z he => (hG S X t A (tt₃.trans ht) hA e z he).2) h1 h2 h3 h4 h6,
      film_rare good (zero_le_one.trans hC) ht0 (fun s hs => scale s (tt₁.trans hs))
        (fun r A e m G hr hA he => hP S X r A e m G (tt₂.trans hr) hA he) h1 h2 h3 h4 h6⟩
  have hW : D.S.W (s / X.α * M) = A ^ 2 := by rw [eT]; exact (spans_at hT0 hA).1
  have hW' : D.S.W (s / X.α) = As ^ 2 := (spans_at hs0 hAs).1
  have hB' : D.S.B (s / X.α) = As / X.d := (spans_at hs0 hAs).2
  -- the contenders are controlled
  let Q := B * (1 + 2 * H) ^ g
  let U := (loss J + 1) * Real.log M
  have hlog : 1 ≤ Real.log M := by
    rw [Real.le_log_iff_exp_le hM0]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hM3
  have hloss : 0 ≤ loss J := by unfold loss budget; linarith
  have hU : 1 ≤ U := by
    have := mul_le_mul (show (1:ℝ) ≤ loss J + 1 by linarith) hlog zero_le_one (by linarith)
    rwa [one_mul] at this
  have hQ0 : 0 ≤ Q := by positivity
  have hQ (e : ℝ) (he : room E d ≤ e) : Q ≤ M ^ e :=
    hroom.trans (Real.rpow_le_rpow_of_exponent_le hM1 he)
  have eTs : s * M / s = M := mul_div_cancel_left₀ _ hs0.ne'
  have size : Q * (U + Real.log (2 + s * M / s) + Real.log (2 + M ^ J)) ^ n ≤ s := by
    rw [eTs]
    have hpos : 0 ≤ U + Real.log (2 + M) + Real.log (2 + M ^ J) := by
      have h1 := Real.log_nonneg (show 1 ≤ 2 + M by linarith)
      have h2 := Real.log_nonneg (show 1 ≤ 2 + M ^ J by
        linarith [Real.rpow_pos_of_pos hM0 J])
      linarith
    refine (mul_le_mul (hQ (1/2) (min_le_right _ _)) hM.long (pow_nonneg hpos _)
      (Real.rpow_nonneg hM0.le _)).trans ?_
    rw [← Real.rpow_add hM0, add_halves, Real.rpow_one]
    exact hMs
  have sites : Q * (U + Real.log (2 + s * M / s) + Real.log (2 + M ^ J)) ^ k ≤
      M ^ (eta E d) := by
    rw [eTs]
    have hpos : 0 ≤ U + Real.log (2 + M) + Real.log (2 + M ^ J) := by
      have h1 := Real.log_nonneg (show 1 ≤ 2 + M by linarith)
      have h2 := Real.log_nonneg (show 1 ≤ 2 + M ^ J by
        linarith [Real.rpow_pos_of_pos hM0 J])
      linarith
    refine (mul_le_mul (hQ (eta E d / 2) (min_le_left _ _)) hM.sites (pow_nonneg hpos _)
      (Real.rpow_nonneg hM0.le _)).trans_eq ?_
    rw [← Real.rpow_add hM0, add_halves]
  have control (r : Fin m → ℝ) : D.law.real {ω |
      Uncontrolled D.S D.v a₀ (s / X.α) M d l r (D.read ω)} ≤ M ^ (-loss J) := by
    have h1 := (hO (2 * H) (by linarith) S X).2 (invScale X.speed) scale 0 (s * M) U 0 le_rfl
      (hs4.trans hsT) hU
    refine (le_trans (film_le ?_) h1).trans ?_
    · filter_upwards [film_support X, regular_film] with w hw hn hbad hω
      obtain ⟨q, h2, h3⟩ := hbad
      refine h3 (control_one (A := invScale X.speed) (t₀ := t₂) (T := s * M) (s := s)
        (D := M ^ J) (H := H) (l := l) (r := r) (σ := spans X t₀ E w₀) hw.1 hn hH hHM hs0 hs4 hsT
        (by rw [eA]; exact hfit) (fun h hh => (hphys.pos h hh).le) (fun _ => rfl) (fun _ => rfl)
        size sites hω ?_)
      rw [eT, hB', ← eAs] at h2
      exact h2
    · refine control_noise hM0 ((hQ 1 ?_).trans_eq (Real.rpow_one _))
      exact (min_le_right _ _).trans (by norm_num)
  have fam := family D (t₁ := t / X.α) (s := s / X.α) (a := a₀) (H := H) (l := l) hd hJ hM.large
    (div_le_div_of_nonneg_right hs3 hα.le) (div_le_div_of_nonneg_right hs hα.le) (by linarith)
    supplied (by change l.fits (M ^ J * D.S.W _) (H * D.S.W _); rw [hW]; exact hfit) control
  dsimp only at fam
  rw [hW, hW', hB', eT] at fam
  obtain ⟨f1, f2, f3⟩ := fam
  have hF := Common.factor_ge ⟨E, w₀, hE, ch, t, by
    exact ht₀.trans ((le_max_left _ _).trans (le_max_left _ _)), B, hB, g, k, n⟩
  have pos (e : ℝ) : 0 ≤ (1 + 4 * (1 + 24 / ch.p)) * M ^ e :=
    mul_nonneg (zero_le_one.trans hF) (Real.rpow_nonneg hM0.le _)
  have ea : a₁ + (a₀ - a₁) = a₀ := by ring
  refine ⟨uniform_shift X (s := a₀ - a₁) (d := 0) (hits_joint _ _ _ _) (pos _) ?_ f1,
    uniform_shift X (s := a₀ - a₁) (d := 0) (wide_joint _ _ _ _ _) (pos _) ?_ f2,
    fun b hb hl => uniform_shift X (s := a₀ - a₁) (d := 0) (wide_at_joint _ _ _ _ _ _) (pos _) ?_
      (f3 (Exchange.moveLayer (a₀ - a₁) b) ⟨?_, ?_⟩ (Exchange.moveLayer_isLayer hl))⟩
  · intro r Y Y' h h'
    have := carry_hits h h'
    rwa [ea, moved_zero] at this
  · intro r Y Y' h h'
    have := carry_wide h h'
    rwa [ea, moved_zero] at this
  · intro r Y Y' h h'
    have := carry_wide_at h h'
    rwa [ea, moved_zero] at this
  · have := Exchange.moveLayer_le (s := a₀ - a₁).mpr hb.1
    rwa [Exchange.moveLayer_before, ea] at this
  · have := Exchange.moveLayer_le (s := a₀ - a₁).mpr hb.2
    rwa [Exchange.moveLayer_after, show a₁ + s * M / X.α + (a₀ - a₁) = a₀ + s * M / X.α by ring]
      at this

end TetrominoDeposition.Mix.Spread
