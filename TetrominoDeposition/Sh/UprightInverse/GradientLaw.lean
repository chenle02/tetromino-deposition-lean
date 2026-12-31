/-
Le Chen. I9, L:sh-i9, Chapter 20. Adapted from Sh/InverseScale/GradientLaw.lean for the
bar with move reward 3/4.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Allowance
public import TetrominoDeposition.Sh.UprightInverse.Rule
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Inverse

open Graphical Cell Ages
open _root_.TetrominoDeposition.Speed (grad)

universe u

/-- The gradient at i from the profile F minus the gradient from the flat profile. -/
def bond (t : Time) (i : ℤ) (p : Profile ℝ × Counts) : ℝ :=
  grad (run (3/4) p.2 full 0 p.1 t) i - grad (run (3/4) p.2 full 0 0 t) i

lemma run_joint (t : Time) (y : ℤ) :
    Measurable fun p : Profile ℝ × Counts => run (3/4) p.2 full 0 p.1 t y := by
  obtain ⟨read, hr, he⟩ := causal (3/4) 0 t y
  simp only [run, he]
  exact hr.comp (((measurable_stopped _).comp
    (measurable_snd.prodMk measurable_const)).prodMk measurable_fst)

lemma bond_meas (t : Time) (i : ℤ) : Measurable (bond t i) := by
  have h₀ (y : ℤ) : Measurable fun p : Profile ℝ × Counts => run (3/4) p.2 full 0 0 t y :=
    (run_meas 0 t y).comp measurable_snd
  unfold bond grad
  exact ((run_joint t (i + 1)).sub (run_joint t i)).sub ((h₀ (i + 1)).sub (h₀ i))

section Path

variable {n : Counts}

lemma run_add (hn : good n) (F : Profile ℝ) (c : ℝ) (t : Time) (y : ℤ) :
    run (3/4) n full 0 (fun x => F x + c) t y = run (3/4) n full 0 F t y + c := by
  have h₁ := run_max (ρ := (3/4)) (b := full) (s := 0) (t := t) (y := y) hn F
  have h₂ := run_max (ρ := (3/4)) (b := full) (s := 0) (t := t) (y := y) hn (fun x => F x + c)
  obtain ⟨x, v, cs, hm, e⟩ := h₁.1
  obtain ⟨x', v', cs', hm', e'⟩ := h₂.1
  have a₁ := h₂.2 ⟨x, v, cs, hm, rfl⟩
  have a₂ := h₁.2 ⟨x', v', cs', hm', rfl⟩
  linarith

lemma run_move (hn : good n) (F : Profile ℝ) (c : ℝ) (d : ℤ) (t : Time) (i : ℤ) :
    run (3/4) (Graphical.shift d n) full 0 (fun x => F (x + d) + c) t i =
      run (3/4) n full 0 F t (i + d) + c := by
  have h := translate_flow (reads_step (3/4)) hn (marks full) d 0 (fun x => F x + c) t
  exact (congrFun h i).trans (run_add hn F c t (i + d))

lemma bond_move (hn : good n) (F : Profile ℝ) (t : Time) (i : ℤ) :
    bond t i (F, n) = bond t 0 (repin (Graphical.shift i F), Graphical.shift i n) := by
  have e₁ : repin (Graphical.shift i F) = fun x => F (x + i) + -F (0 + i) := by
    funext x
    simp only [repin, Graphical.shift, sub_eq_add_neg]
  have e₂ : (0 : Profile ℝ) = fun x : ℤ => (0 : Profile ℝ) (x + i) + (0 : ℝ) := by
    funext x
    simp
  have h₀ (k : ℤ) : run (3/4) (Graphical.shift i n) full 0 0 t k = run (3/4) n full 0 0 t (k + i) := by
    have := run_move hn 0 0 i t k
    rw [← e₂, add_zero] at this
    exact this
  simp only [bond, grad, e₁, run_move hn, h₀]
  rw [show (0 : ℤ) + 1 + i = i + 1 by ring, zero_add]
  ring

/-- For fixed clocks the mean excess over the flat height is nonnegative. -/
lemma excess_nonneg (hn : good n) {ν : Measure (Profile ℝ)} [IsProbabilityMeasure ν]
    (hi : ∀ x : ℤ, Integrable (fun p : Profile ℝ => p x) ν) (h0 : ∀ x : ℤ, ∫ p, p x ∂ν = 0)
    {t : Time} {y : ℤ} (hr : Integrable (fun p => run (3/4) n full 0 p t y) ν) :
    flat n t y ≤ ∫ p, run (3/4) n full 0 p t y ∂ν := by
  obtain ⟨x, cs, q, h, e⟩ := flat_winner hn t y
  have hle (p : Profile ℝ) : p x + flat n t y ≤ run (3/4) n full 0 p t y :=
    (run_max (ρ := (3/4)) (b := full) hn p).2 ⟨x, _, cs, ⟨⟨q, h⟩, rfl⟩, by rw [e]⟩
  have a₁ := integral_mono ((hi x).add (integrable_const (flat n t y))) hr hle
  have a₂ := integral_add (hi x) (integrable_const (μ := ν) (flat n t y))
  rw [h0] at a₂
  refine le_trans (le_of_eq ?_) a₁
  exact (a₂.trans (by simp)).symm

end Path

/-- The stationary profile of slope zero has mean zero at every site. -/
lemma profile_mean {ν : Measure (Profile ℝ)} (hA : Equilibrium.Attains.{u} 0 ν) (x : ℤ) :
    ∫ p, p x ∂ν = 0 := by
  obtain ⟨hP, h0, hl, hi, hs, -⟩ := hA
  have step (d : ℤ) : ∫ p, p (d + 1) ∂ν = ∫ p, p d ∂ν + ∫ p, p 1 ∂ν := by
    have hd : IdentDistrib (fun f : Profile ℝ => repin (Graphical.shift d f)) id ν ν :=
      ⟨(hl d).aemeasurable, aemeasurable_id, by rw [(hl d).map_eq, Measure.map_id]⟩
    have e : ∫ p : Profile ℝ, (p (1 + d) - p (0 + d)) ∂ν = ∫ p, p 1 ∂ν :=
      (hd.comp (measurable_pi_apply (1 : ℤ))).integral_eq
    rw [integral_sub (hi _) (hi _), zero_add, add_comm 1 d] at e
    linarith
  have z : ∫ p, p 0 ∂ν = 0 := by
    rw [integral_congr_ae h0]
    simp
  have line (k : ℕ) : ∫ p, p (k : ℤ) ∂ν = k * ∫ p, p 1 ∂ν := by
    induction k with
    | zero => simpa using z
    | succ k ih =>
      push_cast
      rw [step, ih]
      ring
  have ha : |∫ p, p 1 ∂ν| ≤ 0 := by
    refine ge_of_tendsto hs (eventually_atTop.2 ⟨1, fun k hk => ?_⟩)
    have hk : (0 : ℝ) < k := by exact_mod_cast hk
    have e : ∫ p, p 1 ∂ν = ∫ p : Profile ℝ, (p k / k - 0) ∂ν := by
      simp only [sub_zero]
      rw [integral_div, line, mul_div_cancel_left₀ _ hk.ne']
    rw [e]
    exact abs_integral_le_integral_abs
  have ha : ∫ p, p 1 ∂ν = 0 := abs_nonpos_iff.mp ha
  induction x using Int.induction_on with
  | zero => exact z
  | succ k ih => rw [step, ih, ha, add_zero]
  | pred k ih =>
    have := step (-(k : ℤ) - 1)
    rw [sub_add_cancel, ih, ha, add_zero] at this
    exact this.symm

section Laws

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ν : Measure (Profile ℝ)} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
/-- Independent pairs with the same marginal laws. -/
lemma pair_same {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {N' : Ω' → Counts} {f : Profile ℝ → Profile ℝ} (hf : Measurable f) (ef : ν.map f = ν)
    (hN : Measurable N) (hN' : Measurable N') (e : P.map N = P'.map N') :
    IdentDistrib (fun z : Profile ℝ × Ω => (f z.1, N z.2))
      (fun z : Profile ℝ × Ω' => (z.1, N' z.2)) (ν.prod P) (ν.prod P') := by
  refine ⟨((hf.comp measurable_fst).prodMk (hN.comp measurable_snd)).aemeasurable,
    (measurable_fst.prodMk (hN'.comp measurable_snd)).aemeasurable, ?_⟩
  have h₁ := Measure.map_prod_map ν P hf hN
  have h₂ := Measure.map_prod_map ν P' measurable_id hN'
  rw [Measure.map_id] at h₂
  rw [ef, e] at h₁
  exact h₁.symm.trans h₂

omit [IsProbabilityMeasure ν] in
/-- The difference of the gradients has one law at all sites. -/
lemma bond_same (h : Clocks P N) (hA : Equilibrium.Attains.{u} 0 ν) (t : Time) (i : ℤ) :
    IdentDistrib (fun z : Profile ℝ × Ω => bond t i (z.1, N z.2))
      (fun z => bond t 0 (z.1, N z.2)) (ν.prod P) (ν.prod P) := by
  have hs : Clocks P (fun ω => Graphical.shift i (N ω)) :=
    (shifted_inputs (square_marks h) i).1
  have mf : Measurable fun F : Profile ℝ => repin (Graphical.shift i F) :=
    Measurable.of_eval fun j => (measurable_pi_apply (j + i)).sub (measurable_pi_apply (0 + i))
  have e := (pair_same (ν := ν) mf (hA.2.2.1 i).map_eq hs.1 h.1
    (same_clocks hs h).map_eq).comp (bond_meas t 0)
  refine (IdentDistrib.of_ae_eq ?_ ?_).trans e
  · exact ((bond_meas t i).comp (measurable_fst.prodMk (h.1.comp measurable_snd))).aemeasurable
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (good_ae h)] with z hn
    exact bond_move hn z.1 t i

omit [MeasurableSpace Ω] in
lemma bond_eq (t : Time) (z : Profile ℝ × Ω) :
    grad (run (3/4) (N z.2) full 0 z.1 t) 0 - Equilibrium.bond N t 0 0 z.2 = bond t 0 (z.1, N z.2) := by
  have e : (fun x : ℤ => (0 : ℝ) * x) = 0 := by ext; simp
  have ex : xi (3/4) (N z.2) t 0 = run (3/4) (N z.2) full 0 0 t := by
    funext y
    change run (3/4) (N z.2) full 0 (fun x : ℤ => (0 : ℝ) * x) t y = _
    rw [e]
  simp only [bond, Equilibrium.bond, ex]

omit [IsProbabilityMeasure ν] in
/-- At large times the second moment is at most one, for all clocks and all sites. -/
lemma bond_square (hA : Equilibrium.Attains.{u} 0 ν) (hC : Tilts.CommonPast.{u} 0 ν) : ∃ t₀ : Time,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, t₀ ≤ t → ∀ i : ℤ,
      let D := fun z : Profile ℝ × Ω => bond t i (z.1, N z.2)
      Integrable D (ν.prod P) ∧ Integrable (fun z => D z ^ 2) (ν.prod P) ∧
        ∫ z, D z ^ 2 ∂ν.prod P ≤ 1 := by
  have := hA.1
  obtain ⟨S, mS, P₀, hP₀, N₀, h₀⟩ := clocks_exist.{u}
  obtain ⟨hm, ht⟩ := hC S P₀ N₀ h₀ 2 (by norm_num) (by norm_num) 0
  obtain ⟨t₀, H⟩ := eventually_atTop.1 (ht.eventually_le_const (zero_lt_one' ℝ≥0∞))
  refine ⟨t₀, fun Ω _ P _ N h t htt i => ?_⟩
  have e : (fun z : Profile ℝ × S => Equilibrium.bond N₀ t 0 0 z.2 -
      grad (run (3/4) (N₀ z.2) full 0 z.1 t) 0) = -fun z => bond t 0 (z.1, N₀ z.2) := by
    funext z
    rw [Pi.neg_apply, ← bond_eq, neg_sub]
  have m₀ : MemLp (fun z : Profile ℝ × S => bond t 0 (z.1, N₀ z.2)) 2 (ν.prod P₀) := by
    have k := hm t
    beta_reduce at k
    rw [e] at k
    have k := k.neg
    rwa [neg_neg] at k
  have n₀ : eLpNorm (fun z : Profile ℝ × S => bond t 0 (z.1, N₀ z.2)) 2 (ν.prod P₀) ≤ 1 := by
    have k := H t htt
    beta_reduce at k
    rwa [e, eLpNorm_neg] at k
  have hd : IdentDistrib (fun z : Profile ℝ × Ω => bond t i (z.1, N z.2))
      (fun z : Profile ℝ × S => bond t 0 (z.1, N₀ z.2)) (ν.prod P) (ν.prod P₀) :=
    (bond_same h hA t i).trans ((pair_same measurable_id Measure.map_id h.1 h₀.1
      (same_clocks h h₀).map_eq).comp (bond_meas t 0))
  have m₁ := hd.memLp_iff.mpr m₀
  have n₁ := hd.eLpNorm_eq 2 |>.trans_le n₀
  refine ⟨m₁.integrable (by norm_num), m₁.integrable_sq, ?_⟩
  have e₂ := m₁.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [e₂] at n₁
  have h₃ := ENNReal.ofReal_le_one.mp n₁
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] at h₃
  by_contra! hh
  exact (Real.one_lt_rpow hh (by norm_num)).not_ge h₃

/-- The height from the stationary profile has the mean of the exact speed at every site. -/
lemma run_mean (h : Clocks P N) {v : ℝ} (hA : Equilibrium.Attains.{u} 0 ν) (hG : Equilibrium.Gain.{u} v ν)
    (t : Time) (i : ℤ) :
    Integrable (fun z : Profile ℝ × Ω => run (3/4) (N z.2) full 0 z.1 t i) (ν.prod P) ∧
      ∫ z, run (3/4) (N z.2) full 0 z.1 t i ∂ν.prod P = t * v := by
  obtain ⟨h₁, h₂⟩ := hG Ω P N h t i
  have h₃ : Integrable (fun z : Profile ℝ × Ω => z.1 i) (ν.prod P) :=
    (hA.2.2.2.1 i).comp_fst P
  have e : ∫ z : Profile ℝ × Ω, z.1 i ∂ν.prod P = 0 := by
    rw [integral_fun_fst (μ := ν) (ν := P) (fun p : Profile ℝ => p i), profile_mean hA]
    simp
  have h₄ := h₁.add h₃
  have e₄ := integral_add h₁ h₃
  rw [h₂, e, add_zero] at e₄
  simp only [sub_add_cancel] at e₄
  refine ⟨h₄.congr (Eventually.of_forall fun z => ?_), e₄⟩
  simp

end Laws

end TetrominoDeposition.Sh.Upright.Inverse
