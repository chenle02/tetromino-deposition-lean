/-
Le Chen. Proof of L:mix-a36, first part: the middle route. The walk takes
m steps of one sticky length and follows a moving target. All constants come before the
fraction. Also: a connection contains a route over the half-open interval of ages. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Joins.EndPieces
public import TetrominoDeposition.Ring.Join.Long
import TetrominoDeposition.Ages.BandCurvature
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix.Joins

open Graphical Cell Ring.Join
open Ages (Diagram)

universe v

variable {S : Type v} [MeasurableSpace S]

lemma Linked.mono {X : Diagram S} {s t : ℝ} {x y : ℤ} {K K' : ℝ} {ω : S}
    (h : Linked X s t x y K ω) (hK : K ≤ K') : Linked X s t x y K' ω := by
  obtain ⟨cs, q, h1, h2⟩ := h
  exact ⟨cs, q, h1, h2.trans hK⟩

/-- A connection, read without the launch at its lower end, is a link. -/
lemma linked_of_connects {X : Diagram S} {e f : ℝ} {x y : ℤ} {K : ℝ} {ω : S}
    (h : Connects X e f x y K ω) : Linked X e (f - e) x y K ω := by
  obtain ⟨q, V, ⟨z, r, p, U, W, ⟨cs, h1, -⟩, ⟨ds, h2, -⟩, rfl, -⟩, h3⟩ :=
    h (Ioc (X.physical e) (X.physical f)) Ioo_subset_Ioc_self Ioc_subset_Icc_self
  have e1 : Ioc (X.physical e) (X.physical f) ∩ Ioi (X.physical e) =
      Ioc (X.physical e) (X.physical f) := inter_eq_left.2 fun u hu => hu.1
  have e2 : Ioc (X.physical e) (X.physical f) ∩ {X.physical e} = ∅ := by
    ext u
    simp only [mem_inter_iff, mem_Ioc, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨h4, rfl⟩
    exact lt_irrefl _ h4.1
  rw [e1] at h1
  rw [e2] at h2
  cases h2 with
  | stop _ => exact ⟨cs, _, by rw [add_sub_cancel]; exact h1, by simpa using h3⟩
  | step hu => exact absurd hu (notMem_empty _)

/-- One stage of m steps of sticky length l, on a space that carries the coins. -/
lemma line_coins (X : Diagram S) {c C t₀ : ℝ} {B : ℝ → ℝ} {F : ℝ → Bool → Catalogue × ℝ → ℤ × ℤ}
    {U : ℕ → S → ℝ} (hc : 0 < c) (hC : 0 < C) (hF : Rules.{v} X.α c C t₀ B F)
    (hUm : ∀ j, Measurable (U j)) (hUl : ∀ j, HasLaw (U j) unif X.law) (hUi : iIndepFun U X.law)
    (hXU : IndepFun (fun ω => (X.N ω, X.B ω)) (fun ω j => U j ω) X.law) {l s : ℝ} (hl : t₀ ≤ l)
    (hl0 : 0 ≤ l) (hs : 0 ≤ s) (hA : IsScale X l (B l)) {m : ℕ} (y : ℕ → ℝ) (x₀ : ℤ)
    (hy : ∀ i < m, |y (i + 1) - y i| ≤ c * B l ^ 2 / 2)
    (hx : |y 0 - x₀| / B l ^ 2 ≤ c * m / 4) (ρ T : ℝ) :
    X.law {ω | ¬ ∃ w : ℤ, |y m - w| < ρ ∧ Linked X s (m * l) x₀ w T ω} ≤
      followK c C * ENNReal.ofReal (exp (-(followLam c C * (ρ / B l ^ 2)))) +
        ENNReal.ofReal C ^ m * ENNReal.ofReal (exp (-(c / B l * T))) := by
  have hB : 0 < B l := one_pos.trans_le hA.1
  have hα : (0:ℝ) < X.α := X.pos
  have hd := X.d_pos
  have hl1 : 0 < followLam c C := followLam_pos hc hC
  have hl2 : followLam c C ≤ c / 2 := min_le_left _ _
  have hl3 : followLam c C ≤ c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C)) := min_le_right _ _
  set lam := followLam c C with hlam
  set top := X.physical (s + m * l) with htop
  set Fs : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ := fun _ => F l with hFs
  set ls : ℕ → Time := fun _ => len X l with hls
  set Ls : ℕ → ℝ := fun _ => level X l with hLs
  have hml : 0 ≤ (m : ℝ) * l := by positivity
  have ctop : (top : ℝ) = (s + m * l) / X.α :=
    Real.coe_toNNReal _ (div_nonneg (by linarith) hα.le)
  have cs' : ((X.physical s : Time) : ℝ) = s / X.α := Real.coe_toNNReal _ (div_nonneg hs hα.le)
  have hsum : ∀ k, ((∑ i ∈ Finset.range k, ls i : Time) : ℝ) = k * (l / X.α) := fun k => by
    simp [hls, len_coe X hl0, Finset.sum_const, Finset.card_range]
  have hfit : ∑ i ∈ Finset.range m, ls i ≤ top := by
    rw [← NNReal.coe_le_coe, hsum, ctop, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hα.le
  have hend : stepEnd top ls m = X.physical s := by
    rw [← NNReal.coe_inj, stepEnd, NNReal.coe_sub hfit, hsum, ctop, cs']
    ring
  have tile : ∀ i < m, ∀ j < 0 + i, cut top ls (0 + i) + ls (0 + i) ≤ cut top ls j := by
    intro i hi j hj
    refine cut_tile ?_ j (by simpa using hj)
    refine le_trans (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 ?_)) hfit
    omega
  have mom := fun k τ => step_moments (hF.step l hl) hc rfl hA (hUm k) (hUl k)
    (hXU.comp measurable_id (measurable_pi_apply k)) τ
  have Sf := stage_fail (x₀ := x₀) (Ls := Ls) (y := y) X.clocks (Fs := Fs) (fun _ τ => hF.meas l τ)
    (g := cut top ls) (ls := ls) (fun _ => hF.cut l) hUm hUi hXU (k₀ := 0) (m := m) tile
    (pow_pos hB 2) hc (fun i _ τ => (mom (0 + i) τ).1) (fun i hi => by simpa using hy i hi)
    hl1 hl2 hl3 hx ρ
  have Sc := cost_stage (y := y) (x₀ := x₀) (Ls := Ls) X.clocks (Fs := Fs) (fun _ τ => hF.meas l τ)
    (g := cut top ls) (ls := ls) (fun _ => hF.cut l) hUm hUi hXU (k₀ := 0) (m := m) tile
    (div_pos hc (div_pos hB hd)) (fun i _ τ => (mom (0 + i) τ).2) (T / X.d)
  have steps : ∀ᵐ ω ∂X.law, ∀ k < m, ∀ p,
      (resumeAt (cut top ls k) (shiftCat p (record X.N X.B ω)), U k ω) ∈
        routeSet (Fs k) (ls k) := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [ae_all_iff.mpr fun p => step_route_ae (hF.step l hl) rfl hA (hUm k)
      (hUl k) (hXU.comp measurable_id (measurable_pi_apply k)) p (cut top ls k)] with ω hω _ p
    exact hω p
  set Q := fun ω => walkG Fs y x₀ Ls (cut top ls) m (record X.N X.B ω, fun i => U i ω) with hQ
  have hLsum : ∑ i ∈ Finset.range m, Ls i = (m : ℝ) * level X l := by
    simp [hLs, Finset.sum_const, Finset.card_range]
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add Sf Sc)) |>.trans ?_
  · filter_upwards [good_ae X, steps] with ω h1 h2 hbad
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_le, zero_add] at hn
    obtain ⟨n1, n2⟩ := hn
    obtain ⟨cs, r, hr, hrr⟩ := glue_walk (y := y) (x₀ := x₀) (Ls := Ls) h1.1 h1.2 m hfit h2
    refine hbad ⟨(Q ω).1, n1 le_rfl, cs, r, by rw [hend] at hr; exact hr, ?_⟩
    rw [hLsum] at hrr
    simp only [walkG, sub_zero] at n2
    have h3 : (m : ℝ) * level X l - T / X.d ≤ r := by
      refine le_trans ?_ hrr
      exact sub_le_sub_left n2.le _
    have h4 := mul_le_mul_of_nonneg_left h3 hd.le
    have h5 : X.d * ((m : ℝ) * level X l - T / X.d) =
        m * l * X.speed 0 + X.drift * (m * l) - T := by
      unfold level
      field_simp
    rw [h5] at h4
    linarith
  · refine add_le_add ?_ ?_
    · simp [followK, hlam]
    · refine le_of_eq ?_
      congr 4
      field_simp

/-- The same on the space of the clocks alone. -/
lemma line_prob (X : Diagram S) {c C t₀ : ℝ} {B : ℝ → ℝ} {F : ℝ → Bool → Catalogue × ℝ → ℤ × ℤ}
    (hc : 0 < c) (hC : 0 < C) (hF : Rules.{v} X.α c C t₀ B F) {l s : ℝ} (hl : t₀ ≤ l)
    (hl0 : 0 ≤ l) (hs : 0 ≤ s) (hA : IsScale X l (B l)) {m : ℕ} (y : ℕ → ℝ) (x₀ : ℤ)
    (hy : ∀ i < m, |y (i + 1) - y i| ≤ c * B l ^ 2 / 2)
    (hx : |y 0 - x₀| / B l ^ 2 ≤ c * m / 4) (ρ T : ℝ) :
    X.law {ω | ¬ ∃ w : ℤ, |y m - w| < ρ ∧ Linked X s (m * l) x₀ w T ω} ≤
      followK c C * ENNReal.ofReal (exp (-(followLam c C * (ρ / B l ^ 2)))) +
        ENNReal.ofReal C ^ m * ENNReal.ofReal (exp (-(c / B l * T))) := by
  obtain ⟨-, m1, m2, m3, m4⟩ := coin_space X.clocks
  have hv : (withCoins X).speed = X.speed := Diagram.speed_same _ _ rfl
  have hscale : IsScale (withCoins X) l (B l) := by
    unfold IsScale at hA ⊢
    rwa [hv]
  have key := line_coins (withCoins X) (U := fun j q => q.2 j) hc hC hF m1 m3 m2 m4 hl hl0 hs hscale
    y x₀ hy hx ρ T
  refine le_trans (le_of_eq ?_) key
  rw [← clock_event X.law]
  unfold Linked
  rw [hv]
  rfl

end TetrominoDeposition.Mix.Joins
