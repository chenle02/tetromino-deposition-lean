/-
Le Chen. The edge, module 8: L:power-edge-pair with the constant and
the first age chosen before the fraction. The levels are cut on the sticky clock.
-/
module

public import TetrominoDeposition.Mix.Edge.Choices
public import TetrominoDeposition.Mix.Edge.Connect
public import TetrominoDeposition.Mix.Edge.JoinFilm
public import TetrominoDeposition.Mix.ScoreSticky
public import TetrominoDeposition.Cell.Edge.Joining

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix.Edge

open Graphical Cell Chord Cell.Edge

variable {α : unitInterval} {P : Measure Film}

/-- One of the two choices at a given length, with the bounds of `two_choices`. -/
def ChoiceBounds (α : unitInterval) (P : Measure Film) (C M : ℝ) (sgn : Bool) (l : Time)
    (χ R : Film → ℤ) : Prop :=
  (∀ᵐ f ∂P, passage (frames f) f.val.2 0 l (χ (early l f)) 0 = ↑(R (early l f))) ∧
  Integrable (fun f => (χ (early l f) : ℝ)) P ∧ Integrable (fun f => (χ (early l f) : ℝ) ^ 2) P ∧
  Integrable (fun f => max ((l:ℝ) * v0 P - R (early l f)) 0) P ∧
  (if sgn then (α:ℝ) * l / 2 ≤ ∫ f, (χ (early l f) : ℝ) ∂P ∧
      ∫ f, (χ (early l f) : ℝ) ∂P ≤ α * l + C
    else ∫ f, (χ (early l f) : ℝ) ∂P ≤ -((α:ℝ) * l / 2) ∧
      -((α:ℝ) * l + C) ≤ ∫ f, (χ (early l f) : ℝ) ∂P) ∧
  ∫ f, (χ (early l f) : ℝ) ^ 2 ∂P ≤ C * ((α:ℝ) * l) ^ 2 ∧
  ∫ f, max ((l:ℝ) * v0 P - R (early l f)) 0 ∂P ≤ C * M

/-- The two choices, made total in the length. The constants come before the fraction. -/
theorem choice_all : ∃ C l₀ : ℝ, 0 < C ∧ 1 ≤ l₀ ∧ ∀ (α : unitInterval) (P : Measure Film)
    [IsProbabilityMeasure P] (ε K T : ℝ), Triple α P ε K T →
    ∃ χ R : Bool → Time → Film → ℤ,
      (∀ b l, Measurable (χ b l)) ∧ (∀ b l, Measurable (R b l)) ∧
      ∀ b (l : Time), l₀ ≤ (α:ℝ) * l → (α:ℝ) * l ≤ T →
        ChoiceBounds α P C (Mu α K l) b l (χ b l) (R b l) := by
  obtain ⟨C₁, l₁, hC₁, hl₁, hR⟩ := two_choices
  obtain ⟨C₂, l₂, hC₂, hl₂, hL⟩ := two_choices_left
  refine ⟨max C₁ C₂, max l₁ l₂, lt_max_of_lt_left hC₁, hl₁.trans (le_max_left _ _),
    fun α P _ ε K T E => ?_⟩
  have hch : ∀ (sgn : Bool) (l : Time), ∃ χ R : Film → ℤ, Measurable χ ∧ Measurable R ∧
      (max l₁ l₂ ≤ (α:ℝ) * l → (α:ℝ) * l ≤ T →
        ChoiceBounds α P (max C₁ C₂) (Mu α K l) sgn l χ R) := by
    intro sgn l
    by_cases h : max l₁ l₂ ≤ (α:ℝ) * l ∧ (α:ℝ) * l ≤ T
    · have hM : 0 < Mu α K l := E.scale_pos (by linarith [h.1, le_max_left l₁ l₂])
      cases sgn
      · obtain ⟨χ, R, hχ, hRm, hae, h1, h2, h3, h4, h5, h6, h7⟩ :=
          hL α P ε K T E l ((le_max_right _ _).trans h.1) h.2
        refine ⟨χ, R, hχ, hRm, fun _ _ => ⟨hae, h1, h2, h3, ?_, h6.trans ?_, h7.trans ?_⟩⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨h4, by linarith [le_max_right C₁ C₂]⟩
        · gcongr; exact le_max_right _ _
        · gcongr; exact le_max_right _ _
      · obtain ⟨χ, R, hχ, hRm, hae, h1, h2, h3, h4, h5, h6, h7⟩ :=
          hR α P ε K T E l ((le_max_left _ _).trans h.1) h.2
        refine ⟨χ, R, hχ, hRm, fun _ _ => ⟨hae, h1, h2, h3, ?_, h6.trans ?_, h7.trans ?_⟩⟩
        · simp only [↓reduceIte]
          exact ⟨h4, by linarith [le_max_left C₁ C₂]⟩
        · gcongr; exact le_max_left _ _
        · gcongr; exact le_max_left _ _
    · exact ⟨0, 0, measurable_const, measurable_const, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose χ R hχ hR' hf using hch
  exact ⟨χ, R, hχ, hR', hf⟩

/-- One level: the counts are fixed by the displacement d at the start of the level. Lengths are
read on the sticky clock, a = α l, so the constants do not contain the fraction. -/
theorem level_uniform {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hcρ : MarkedClocks α ρ frames flags) (k : Kit) (v0 : ℝ)
    (hch : ∀ b, Measurable (k.ch b)) (hwt : ∀ b, Measurable (k.wt b))
    {C : ℝ} (hC : 0 < C) (hL1 : 1 ≤ (α:ℝ) * k.l)
    (m : Bool → ℝ) (hm : ∀ b, ∫ G, (k.ch b (early k.l G) : ℝ) ∂ρ = m b)
    (hi : ∀ b, Integrable (fun G => (k.ch b (early k.l G) : ℝ)) ρ)
    (hi2 : ∀ b, Integrable (fun G => (k.ch b (early k.l G) : ℝ) ^ 2) ρ)
    (hsq : ∀ b, ∫ G, (k.ch b (early k.l G) : ℝ) ^ 2 ∂ρ ≤ C * ((α:ℝ) * k.l) ^ 2)
    (hT1 : (α:ℝ) * k.l / 2 ≤ m true) (hT2 : m true ≤ α * k.l + C)
    (hF1 : m false ≤ -((α:ℝ) * k.l / 2)) (hF2 : -((α:ℝ) * k.l + C) ≤ m false)
    (n : ℕ) (hn : 1 ≤ n) {θ θ' c : ℝ} (hc : 0 < c)
    (hθ : θ ≤ n * ((α:ℝ) * k.l) / 2) (hθ' : c * n * ((α:ℝ) * k.l) ≤ θ') (d : ℤ) (hd : |(d:ℝ)| ≤ θ) :
    ρ {g | θ' < |(d : ℝ) - (k.blk v0 (fun j => decide (j <
      ⌊((d:ℝ) + n * -m false) / (m true + -m false)⌋₊)) n 0 0 g).1|} ≤
      ENNReal.ofReal ((8 * (1 + C) ^ 2 + 2 * C) / (c ^ 2 * n)) := by
  set L : ℝ := (α:ℝ) * k.l with hL
  set mR := m true
  set mL := -m false
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hLp : 0 < L := by linarith
  have hcs := fun b => centred_sq (μ := ρ) (hi b) (hi2 b)
  have hV : ∀ b, ∫ G, ((k.ch b (early k.l G) : ℝ) - m b) ^ 2 ∂ρ ≤ C * L ^ 2 := fun b => by
    rw [← hm b]; exact (hcs b).2.trans (hsq b)
  have hi2' : ∀ b, Integrable (fun G => ((k.ch b (early k.l G) : ℝ) - m b) ^ 2) ρ := fun b => by
    rw [← hm b]; exact (hcs b).1
  have hθ'p : 0 < θ' := lt_of_lt_of_le (by positivity) hθ'
  have hcheb := blk_cheb k v0 (fun j => decide (j <
      ⌊((d:ℝ) + n * -m false) / (m true + -m false)⌋₊)) hcρ hch hwt m hi hi2' hm hV n d hθ'p
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hαL : 0 < L / 2 := by positivity
  have hpos : 0 < mR := lt_of_lt_of_le hαL hT1
  have hposL : 0 < mL := by simp only [mL]; linarith
  have hnL : (0:ℝ) ≤ n * L := by positivity
  have hθR : θ ≤ n * mR := by
    have : (n:ℝ) * L / 2 = n * (L / 2) := by ring
    rw [this] at hθ
    exact hθ.trans (mul_le_mul_of_nonneg_left hT1 (by positivity))
  have hθL : θ ≤ n * mL := by
    have : (n:ℝ) * L / 2 = n * (L / 2) := by ring
    rw [this] at hθ
    exact hθ.trans (mul_le_mul_of_nonneg_left (by simp only [mL]; linarith) (by positivity))
  have hd1 : -((n : ℝ) * mL) ≤ d := by
    have := neg_abs_le (d : ℝ); linarith
  have hd2 : (d : ℝ) ≤ n * mR := by
    have := le_abs_self (d : ℝ); linarith
  obtain ⟨ha, hD0, hD1⟩ := count_mean hpos hposL hd1 hd2
  set a := ⌊((d:ℝ) + n * mL) / (mR + mL)⌋₊ with hadef
  have hsum : ∑ j ∈ range n, m (decide (j < a)) = (a : ℝ) * mR - ((n - a : ℕ) : ℝ) * mL := by
    have e1 : ∀ j, m (decide (j < a)) = if j < a then m true else m false := by
      intro j
      by_cases h : j < a <;> simp [h]
    rw [sum_congr rfl fun j _ => e1 j, sum_ite_range, min_eq_left ha]
    simp only [mR, mL]; ring
  rw [hsum]
  set D := (d : ℝ) - ((a : ℝ) * mR - ((n - a : ℕ) : ℝ) * mL) with hD
  have h1 : mR + mL ≤ 2 * ((1 + C) * L) := by
    have : C ≤ C * L := by nlinarith
    simp only [mR, mL]; linarith
  have hDb : D ^ 2 ≤ (2 * ((1 + C) * L)) ^ 2 := pow_le_pow_left₀ hD0 (hD1.trans h1) 2
  have hA : 2 * D ^ 2 + 2 * ((n : ℝ) * (C * L ^ 2)) ≤ (8 * (1 + C) ^ 2 + 2 * C) * n * L ^ 2 := by
    have hL2 : (0:ℝ) ≤ L ^ 2 := sq_nonneg _
    have h8 : 8 * (1 + C) ^ 2 * L ^ 2 ≤ 8 * (1 + C) ^ 2 * n * L ^ 2 := by
      have : (0:ℝ) ≤ 8 * (1 + C) ^ 2 * L ^ 2 := by positivity
      nlinarith
    have : 2 * D ^ 2 ≤ 8 * (1 + C) ^ 2 * L ^ 2 := by nlinarith
    nlinarith
  exact cheb_ratio (by linarith) hLp hc (by positivity) hA hθ'

/-- The shortfalls of all levels add up to the scale of the full length. -/
lemma shortfall_uniform {ε K T : ℝ} (E : Triple α P ε K T) {C : ℝ} (hC : 0 ≤ C) {r : Time}
    (hr : 0 < (r:ℝ)) {J : ℕ}
    (hJ : (1:ℝ) ≤ J) (I : ℕ) {Sg : ℝ}
    (hSb : ∑ i ∈ range I, ((i:ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ i ≤ Sg) :
    ∑ i ∈ range I, (nnJ J i : ℝ) * (C * Mu α K (lev r J i)) ≤
      C * J * Mu α K r * Sg := by
  have hterm : ∀ i ∈ range I, (nnJ J i : ℝ) * (C * Mu α K (lev r J i)) ≤
      C * J * Mu α K r * (((i:ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ i) := by
    intro i _
    have hl : (lev r J i : ℝ) ≤ r * (1 / 2) ^ i := by
      rw [lev_coe, one_div_pow, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity)
        (by positivity)]
      have : (0:ℝ) < (r:ℝ) * 2 ^ i := by positivity
      nlinarith
    have hα := E.pos
    have hb := Mr_le_of K ((α:ℝ) * r) ((α:ℝ) * lev r J i) (by linarith [E.one_le]) (by positivity)
      (by positivity) (i := i) (by
        calc (α:ℝ) * lev r J i ≤ α * (r * (1 / 2) ^ i) := mul_le_mul_of_nonneg_left hl hα.le
          _ = α * r * (1 / 2) ^ i := by ring)
    have hb' : Mu α K (lev r J i) ≤ Mu α K r * ((1 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ i := by
      unfold Mu
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hb E.root_pos.le
    simp only [nnJ]; push_cast
    have hJ0' : (0:ℝ) ≤ J * ((i:ℝ) + 1) ^ 2 * C := by positivity
    calc (J:ℝ) * ((i:ℝ) + 1) ^ 2 * (C * Mu α K (lev r J i))
        = J * ((i:ℝ) + 1) ^ 2 * C * Mu α K (lev r J i) := by ring
      _ ≤ J * ((i:ℝ) + 1) ^ 2 * C * (Mu α K r * ((1 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ i) :=
          mul_le_mul_of_nonneg_left hb' hJ0'
      _ = _ := by ring
  refine (sum_le_sum hterm).trans ?_
  have hM : 0 ≤ Mu α K r := (E.scale_pos (mul_pos E.pos hr)).le
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hSb (by positivity)

/-- The joining argument for a fixed length r ≥ 12 J l₀ on the sticky clock: outside a set of mass
at most η, a path from x at time 0 to 0 at time r with the weight of the levels and of the last
connection. -/
theorem join_uniform {P : Measure Film} [IsProbabilityMeasure P] {ε K T : ℝ}
    (E : Triple α P ε K T) (χ R : Bool → Time → Film → ℤ)
    (hχm : ∀ b l, Measurable (χ b l)) (hRm : ∀ b l, Measurable (R b l))
    {C l₀ : ℝ} (hC : 0 < C) (hl₀1 : 1 ≤ l₀)
    (hfacts : ∀ b (l : Time), l₀ ≤ (α:ℝ) * l → (α:ℝ) * l ≤ T →
      ChoiceBounds α P C (Mu α K l) b l (χ b l) (R b l))
    {η : ℝ} (hη : 0 < η) {J : ℕ} (hJ1 : (1:ℝ) ≤ J)
    (hJa : (3200 * (8 * (1 + C) ^ 2 + 2 * C) / (1:ℝ) ^ 2 +
      64 * (8 * (1 + C) ^ 2 + 2 * C) / (1:ℝ) ^ 2) / η ≤ J)
    (hJb : 2 * |Real.log (8 / η)| ≤ J) {Sg : ℝ}
    (hSb : ∀ k : ℕ, ∑ i ∈ range k, ((i:ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ i ≤ Sg)
    {r : Time} {I' : ℕ} (hImin : ∀ i < I' + 1, 12 * J * l₀ * 2 ^ i ≤ ((age α r : Time) : ℝ))
    (hIs : ((age α r : Time) : ℝ) < 12 * J * l₀ * 2 ^ (I' + 1)) (hT : (α:ℝ) * r ≤ T) (x : ℤ)
    (hx : |(x:ℝ)| ≤ α * r / 120) :
    ∃ τ : Time, (α:ℝ) * τ = ((age α r : Time) : ℝ) *
        (((I' + 1 : ℕ) : ℝ) ^ 2 + 4 * (I' + 1 : ℕ) + 6) / (6 * 2 ^ (I' + 1)) ∧ 2 ≤ (α:ℝ) * τ ∧
      ∃ Bad : Set Film, P Bad ≤ ENNReal.ofReal η ∧ ∀ f, readyFilm f → f ∉ Bad → ∃ q : ℤ,
        (q : WithBot ℤ) ≤ passage (frames f) f.val.2 0 r x 0 ∧
        ((r:ℝ) - τ) * v0 P + ((1 - (α:ℝ)) * τ - √(8 / η) * √(τ:ℝ) - 1) -
          (4 * C * J * Sg / η + 1) * Mu α K r ≤ q := by
  have hα := E.pos
  have hcρ := E.clocks
  set I := I' + 1 with hIdef
  set Q : ℝ := 8 * (1 + C) ^ 2 + 2 * C with hQdef
  have hQ : 0 < Q := by positivity
  have hJ : 0 < J := by exact_mod_cast (zero_lt_one.trans_le hJ1)
  have hJ0 : (0:ℝ) < J := by linarith
  have hag := age_coe α r
  have hr12 : 12 * J * l₀ ≤ ((age α r : Time) : ℝ) := by
    have := hImin 0 (by omega); simpa using this
  have hra0 : (0:ℝ) < ((age α r : Time) : ℝ) := lt_of_lt_of_le (by positivity) hr12
  have hr0 : (0:ℝ) < r := pos_of_mul_pos_right (hag ▸ hra0) hα.le
  have hlag : ∀ i, (lev (age α r) J i : ℝ) = α * lev r J i := fun i => by
    rw [lev_coe, lev_coe, hag]; ring
  set pl := jplan P χ R r J x (v0 P) with hpl
  have hlevge : ∀ i < I, l₀ ≤ (α:ℝ) * lev r J i := fun i hi => by
    rw [← hlag, lev_coe, le_div_iff₀ (by positivity)]; have := hImin i hi; linarith
  have hlevle : ∀ i, (α:ℝ) * lev r J i ≤ α * r := fun i => by
    rw [lev_coe]
    refine mul_le_mul_of_nonneg_left ?_ hα.le
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have h2 : (1:ℝ) ≤ 12 * J * 2 ^ i := by nlinarith
    nlinarith
  have hfa : ∀ i < I, ∀ b, ChoiceBounds α P C (Mu α K (lev r J i)) b
      (lev r J i) (χ b (lev r J i)) (R b (lev r J i)) := fun i hi b =>
    hfacts b (lev r J i) (hlevge i hi) ((hlevle i).trans hT)
  -- time
  have htot := jtot P χ R r hJ x (v0 P) I
  have htotle : pl.tot I ≤ r := by
    rw [← NNReal.coe_le_coe, htot]
    have : 0 ≤ (r:ℝ) * ((I:ℝ) ^ 2 + 4 * I + 6) / (6 * 2 ^ I) := by positivity
    linarith
  set τ : Time := r - pl.tot I with hτdef
  have hτr : τ + pl.tot I = r := tsub_add_cancel_of_le htotle
  set τa : ℝ := (α:ℝ) * τ with hτa
  have hτ : τa = ((age α r : Time) : ℝ) *
      (((I' + 1 : ℕ) : ℝ) ^ 2 + 4 * (I' + 1 : ℕ) + 6) / (6 * 2 ^ (I' + 1)) := by
    rw [hτa, hτdef, NNReal.coe_sub htotle, htot, hag]; ring
  obtain ⟨hτlo, -⟩ := tau_bounds (hImin I' (by omega)) hIs
  have hτ6 : 6 * (J:ℝ) ≤ τa := by
    rw [hτ]; refine le_trans ?_ hτlo
    push_cast
    have : (0:ℝ) ≤ I' := Nat.cast_nonneg _
    have h6 : (6:ℝ) ≤ ((I':ℝ) + 1) ^ 2 + 4 * ((I':ℝ) + 1) + 6 := by nlinarith
    have hJl : (J:ℝ) ≤ J * l₀ := le_mul_of_one_le_right hJ0.le hl₀1
    have : (J:ℝ) * l₀ * 6 ≤ J * l₀ * (((I':ℝ) + 1) ^ 2 + 4 * ((I':ℝ) + 1) + 6) :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    linarith
  have hτ2 : (2:ℝ) ≤ τa := by linarith
  -- the kits
  have hchm : ∀ i b, Measurable ((pl.kit i).ch b) := fun i b => hχm b (lev r J i)
  have hwtm : ∀ i b, Measurable ((pl.kit i).wt b) := fun i b => hRm b (lev r J i)
  have hG : ∀ i < I, ∀ b, pastLaw P (pl.kit i).l ((pl.kit i).goodSet b)ᶜ = 0 := by
    intro i hi b
    have hae := (hfa i hi b).1
    have hready := film_ready hcρ
    show pastLaw P (lev r J i) ((jkit χ R r J i).goodSet b)ᶜ = 0
    rw [pastLaw, Measure.map_apply (early_meas _)
      (kit_goodSet_meas (jkit χ R r J i) (hchm i) (hwtm i) b).compl,
      measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae, hready] with f h1 h2
    simp only [Set.mem_preimage, Set.mem_compl_iff, not_not]
    show probe (initialWindow (lev r J i)) (χ b (lev r J i) (early (lev r J i) f)) 0
      (R b (lev r J i) (early (lev r J i) f)) (tape (early (lev r J i) f))
    rw [probe_early_iff h2, h1]
  set c : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (C * Mu α K (lev r J i)) with hcdef
  have hS : ∀ i < I, ∀ b,
      ∫⁻ G, ENNReal.ofReal ((pl.kit i).sf pl.v0 b (early (pl.kit i).l G)) ∂P ≤ c i := by
    intro i hi b
    have hf := hfa i hi b
    show ∫⁻ G, ENNReal.ofReal (max ((lev r J i : ℝ) * v0 P - R b (lev r J i)
      (early (lev r J i) G)) 0) ∂P ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hf.2.2.2.1
      (Filter.Eventually.of_forall fun G => le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal hf.2.2.2.2.2.2
  -- the levels
  set θ := jθ 1 1 (age α r) J I τa with hθdef
  have hstep : ∀ i < I, ∀ d : ℤ, |(d : ℝ)| ≤ θ i →
      P {g | θ (i + 1) < |(d : ℝ) - ((pl.kit i).blk pl.v0 (pl.typ i d) (pl.nn i) 0 0 g).1|} ≤
        ENNReal.ofReal (Q / (jc 1 1 I i ^ 2 * nnJ J i)) := by
    intro i hi d hd
    have hT' := (hfa i hi true).2.2.2.2.1
    have hF' := (hfa i hi false).2.2.2.2.1
    simp only [↓reduceIte] at hT'
    simp only [Bool.false_eq_true, ↓reduceIte] at hF'
    have hn : 1 ≤ nnJ J i := by exact_mod_cast hJ1.trans (nnJ_ge J i)
    have hcpos : 0 < jc 1 1 I i := by simp only [jc]; split_ifs <;> positivity
    have hθle : θ i ≤ (nnJ J i : ℝ) * ((α:ℝ) * lev r J i) / 2 := by
      simp only [hθdef, jθ, hi, ↓reduceIte]
      rw [hlag]
      have : (0:ℝ) ≤ nnJ J i * (α * lev r J i) := by positivity
      linarith
    obtain ⟨-, hnext⟩ := theta_next (a := 1) (d₀ := 1) (I' := I') one_pos one_pos hJ hra0 hi hτ hτ2
    rw [hlag] at hnext
    exact level_uniform hcρ (jkit χ R r J i) (v0 P) (hchm i) (hwtm i) hC
      (hl₀1.trans (hlevge i hi)) (jm P χ r J i) (fun b => rfl) (fun b => (hfa i hi b).2.1)
      (fun b => (hfa i hi b).2.2.1) (fun b => (hfa i hi b).2.2.2.2.2.1) hT'.1 hT'.2 hF'.1 hF'.2
      (nnJ J i) hn hcpos hθle hnext d hd
  have hx0 : |(pl.x : ℝ)| ≤ θ 0 := by
    have : θ 0 = (α:ℝ) * r / 120 := by
      simp only [hθdef, jθ, show 0 < I by omega, ↓reduceIte, nnJ, lev_coe, hag]
      push_cast
      field_simp
      ring
    rw [this]; exact hx
  -- the last connection keeps the vertical rings on its way
  have hτ0 : 0 < τ := by
    rw [← NNReal.coe_pos]; exact pos_of_mul_pos_right (by rw [← hτa]; linarith) hα.le
  set lam : ℝ := √(8 / η) with hlam
  have hlam0 : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  set w : ℤ := ⌊(1 - (α:ℝ)) * τ - lam * √(τ:ℝ)⌋ with hw
  have hfin : ∀ d : ℤ, |(d : ℝ)| ≤ θ I →
      P {f | ¬ probe (initialWindow τ) d 0 w (tape (early τ f))} ≤ ENNReal.ofReal (η / 4) := by
    intro d hd
    have hθI : θ I = 1 * (τa - 1) / 2 := by simp [hθdef, jθ]
    rw [hθI] at hd
    refine (last_conn hcρ hα hτ0 (by linarith) hlam0 (Int.floor_le _)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 1 / lam ^ 2 = η / 8 := by
      rw [hlam, Real.sq_sqrt (by positivity)]; field_simp
    have h2 : Real.exp (-((α:ℝ) * τ / 8)) ≤ η / 8 := by
      calc Real.exp (-((α:ℝ) * τ / 8)) ≤ Real.exp (-Real.log (8 / η)) := by
            refine Real.exp_le_exp.mpr ?_
            have := le_abs_self (Real.log (8 / η))
            linarith
        _ = η / 8 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
    linarith
  -- Markov's threshold
  set M : ℝ := Mu α K r with hMdef
  have hM : 0 < M := E.scale_pos (by rw [← hag]; exact hra0)
  have hSg : 0 ≤ Sg := by simpa using hSb 0
  set Cs0 : ℝ := 4 * C * J * Sg / η + 1 with hCs0
  have hCs0p : 0 < Cs0 := by positivity
  set Cs : ℝ≥0∞ := ENNReal.ofReal (Cs0 * M) with hCsdef
  have hCs : Cs ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hCs' : Cs ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨Bad, hBad, hpath⟩ := film_join_weight hcρ pl hchm hwtm I hG hS θ
    (fun i => ENNReal.ofReal (Q / (jc 1 1 I i ^ 2 * nnJ J i))) hstep hx0 τ w hfin hCs hCs'
  -- the mass of the bad set
  have hsumE := sum_e_bound (a := 1) (d₀ := 1) (I' := I') hQ one_pos one_pos hη hJ1 hJa
  have hMarkov : (∑ i ∈ range I, (pl.nn i : ℝ≥0∞) * c i) / Cs ≤ ENNReal.ofReal (η / 4) := by
    have e1 : ∑ i ∈ range I, (pl.nn i : ℝ≥0∞) * c i =
        ENNReal.ofReal (∑ i ∈ range I, (nnJ J i : ℝ) * (C * Mu α K (lev r J i))) := by
      have hnn : ∀ i ∈ range I, 0 ≤ (nnJ J i : ℝ) * (C * Mu α K (lev r J i)) := by
        intro i _
        have : 0 ≤ Mu α K (lev r J i) := div_nonneg (mul_nonneg (by linarith [E.one_le])
          (Real.rpow_nonneg (by positivity) _)) (Real.sqrt_nonneg _)
        positivity
      rw [ENNReal.ofReal_sum_of_nonneg hnn]
      refine sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rfl
    rw [e1, hCsdef, ← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum := shortfall_uniform E hC.le hr0 hJ1 I (hSb I)
    rw [div_le_iff₀ (by positivity)]
    have hCs4 : 4 * C * J * Sg / η ≤ Cs0 := by simp only [hCs0]; linarith
    rw [div_le_iff₀ hη] at hCs4
    have := mul_le_mul_of_nonneg_right hCs4 hM.le
    linarith
  have hBadη : P Bad ≤ ENNReal.ofReal η := by
    have hs : ∑ i ∈ range I, ENNReal.ofReal (Q / (jc 1 1 I i ^ 2 * nnJ J i)) ≤
        ENNReal.ofReal (η / 2) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg hQ.le (by positivity)]
      exact ENNReal.ofReal_le_ofReal hsumE
    calc P Bad ≤ _ := hBad
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) :=
          add_le_add (add_le_add hs le_rfl) hMarkov
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  -- the path
  refine ⟨τ, hτ, hτ2, Bad, hBadη, fun f hf hb => ?_⟩
  obtain ⟨q, hq, hqv⟩ := hpath f hf hb
  rw [hτr] at hq
  refine ⟨q, hq, ?_⟩
  have hCsr : Cs.toReal = Cs0 * M := ENNReal.toReal_ofReal (by positivity)
  rw [hCsr] at hqv
  have hrr : (τ:ℝ) + (pl.tot I : ℝ) = r := by rw [← NNReal.coe_add, hτr]
  have hqv' : (pl.tot I : ℝ) * v0 P + w - Cs0 * M ≤ q := hqv
  have e : (pl.tot I : ℝ) = r - τ := by linarith
  rw [e] at hqv'
  have hwl := Int.lt_floor_add_one ((1 - (α:ℝ)) * τ - lam * √(τ:ℝ))
  rw [← hw] at hwl
  linarith

/-- The speed at slope zero exceeds the vertical rate by at most a constant times √α. -/
lemma v0_le {ε K T : ℝ} [IsProbabilityMeasure P] (E : Triple α P ε K T) :
    v0 P - (1 - (α:ℝ)) ≤ √(α:ℝ) * (1 + 8 * (Real.exp 1 + 1)) := by
  let X : Ages.Diagram Film := ⟨α, E.pos, P, inferInstance, frames, flags, E.clocks⟩
  have h := (sticky_speed X).2.2.2
  have hs := E.root_pos
  have hα := E.pos
  have e : X.speed 0 = v0 P / √(α:ℝ) - √(α:ℝ) * ((1 - (α:ℝ)) / α) := by
    unfold Ages.Diagram.speed Ages.Diagram.drift Ages.Diagram.d v0
    rw [zero_div]
  rw [e] at h
  have h2 := mul_le_mul_of_nonneg_left h hs.le
  have e2 : √(α:ℝ) * (v0 P / √(α:ℝ) - √(α:ℝ) * ((1 - (α:ℝ)) / α)) = v0 P - (1 - (α:ℝ)) := by
    rw [mul_sub, mul_div_cancel₀ _ hs.ne', ← mul_assoc, E.root_sq, mul_div_cancel₀ _ hα.ne']
  rwa [e2] at h2

/-- **L:power-edge-pair, uniformly.** For each η the constant and the first age come before the
fraction, the measure, the defect, the size bound and the horizon. -/
theorem edge_pair {η : ℝ} (hη : 0 < η) : ∃ C r₀ : ℝ, 0 < C ∧ 1 ≤ r₀ ∧
    ∀ (α : unitInterval) (P : Measure Film) [IsProbabilityMeasure P] (ε K T : ℝ),
      Triple α P ε K T → ∀ r : Time, r₀ ≤ (α:ℝ) * r → (α:ℝ) * r ≤ T → ∀ x : ℤ,
      |(x:ℝ)| ≤ α * r / 120 → ∃ Bad : Set Film, P Bad ≤ ENNReal.ofReal η ∧
        ∀ f, readyFilm f → f ∉ Bad → ∃ q : ℤ,
          passage (frames f) (marks (flags f)) 0 r x 0 = ↑q ∧
          (r:ℝ) * v0 P - C * Mu α K r ≤ q := by
  obtain ⟨C, l₀, hC, hl₀1, hfam⟩ := choice_all
  obtain ⟨A, hA, hAb⟩ := poly_le_exp
  obtain ⟨Sg, hSg, hSb⟩ := geom_sq_bound
  set Q : ℝ := 8 * (1 + C) ^ 2 + 2 * C with hQdef
  have hQ : 0 < Q := by positivity
  set J0 : ℝ := (3200 * Q / (1:ℝ) ^ 2 + 64 * Q / (1:ℝ) ^ 2) / η + 2 * |Real.log (8 / η)| + 1
  set J : ℕ := ⌈J0⌉₊ with hJdef
  have hJ0 : (3200 * Q / (1:ℝ) ^ 2 + 64 * Q / (1:ℝ) ^ 2) / η + 2 * |Real.log (8 / η)| + 1 ≤ J :=
    Nat.le_ceil J0
  have hA1 : 0 ≤ (3200 * Q / (1:ℝ) ^ 2 + 64 * Q / (1:ℝ) ^ 2) / η := by positivity
  have hA2 : 0 ≤ |Real.log (8 / η)| := abs_nonneg _
  have hJ1 : (1 : ℝ) ≤ J := by linarith only [hJ0, hA1, hA2]
  have hJa : (3200 * Q / (1:ℝ) ^ 2 + 64 * Q / (1:ℝ) ^ 2) / η ≤ J := by
    linarith only [hJ0, hA2]
  have hJb : 2 * |Real.log (8 / η)| ≤ J := by linarith only [hJ0, hA1]
  set g : ℝ := 1 + 8 * (Real.exp 1 + 1) + √(8 / η) + 1 with hgdef
  have hg : 0 < g := by positivity
  set Cs0 : ℝ := 4 * C * J * Sg / η + 1 with hCs0
  set CF : ℝ := 2 * J * l₀ * A * |g| with hCF
  refine ⟨Cs0 + CF, 12 * J * l₀, by positivity, by nlinarith,
    fun α P _ ε K T E r hr hT x hx => ?_⟩
  have hα := E.pos
  have hs := E.root_pos
  obtain ⟨χ, R, hχm, hRm, hfacts⟩ := hfam α P ε K T E
  have hr' : 12 * J * l₀ ≤ ((age α r : Time) : ℝ) := by rw [age_coe]; exact hr
  obtain ⟨I', hImin, hIs⟩ := level_count (r := ((age α r : Time) : ℝ)) (a := 12 * J * l₀)
    (by positivity) hr'
  obtain ⟨τ, hτ, hτ2, Bad, hBad, hpath⟩ := join_uniform E χ R hχm hRm hC hl₀1 hfacts hη
    hJ1 hJa hJb hSb hImin hIs hT x hx
  refine ⟨Bad, hBad, fun f hf hb => ?_⟩
  obtain ⟨-, hτhi⟩ := tau_bounds (hImin I' (by omega)) hIs
  have h2I : (2:ℝ) ^ (I' + 1) ≤ ((age α r : Time) : ℝ) := by
    have h1 := hImin I' (by omega)
    have h2 : (2:ℝ) ≤ 12 * J * l₀ := by nlinarith
    have h3 : (0:ℝ) < 2 ^ I' := by positivity
    rw [pow_succ]
    nlinarith
  have hcost : (α:ℝ) * τ * g ≤ CF * (K * ((age α r : Time) : ℝ) ^ Cell.Edge.ae) :=
    cost_real (τ := (α:ℝ) * τ) (v0 := g) (I := I' + 1) (K := K) (r := ((age α r : Time) : ℝ))
      (by positivity) (by linarith) hA E.one_le (by positivity)
      ((le_of_eq hτ).trans hτhi) h2I (by exact_mod_cast hAb (I' + 1))
  -- the loss of the last connection, on the scale 1/√α
  have hloss : (τ:ℝ) * v0 P - ((1 - (α:ℝ)) * τ - √(8 / η) * √(τ:ℝ) - 1) ≤ CF * Mu α K r := by
    have e1 : CF * Mu α K r = CF * (K * ((age α r : Time) : ℝ) ^ Cell.Edge.ae) / √(α:ℝ) := by
      rw [Mu, age_coe]; ring
    rw [e1, le_div_iff₀ hs]
    refine le_trans ?_ hcost
    have hv := mul_le_mul_of_nonneg_left (v0_le E) (mul_nonneg τ.2 hs.le)
    have hq : √(τ:ℝ) * √(α:ℝ) ≤ α * τ := by
      rw [← Real.sqrt_mul (NNReal.coe_nonneg τ), mul_comm (τ:ℝ)]
      exact Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
    have hq2 := mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg (8 / η))
    have h1 : √(α:ℝ) ≤ α * τ := Triple.root_le.trans (by linarith)
    have hsq := E.root_sq
    calc ((τ:ℝ) * v0 P - ((1 - (α:ℝ)) * τ - √(8 / η) * √(τ:ℝ) - 1)) * √(α:ℝ)
        = (τ:ℝ) * √(α:ℝ) * (v0 P - (1 - (α:ℝ))) + √(8 / η) * (√(τ:ℝ) * √(α:ℝ)) + √(α:ℝ) := by
          ring
      _ ≤ (τ:ℝ) * √(α:ℝ) * (√(α:ℝ) * (1 + 8 * (Real.exp 1 + 1))) +
          √(8 / η) * (α * τ) + α * τ := by
          have hv' : (τ:ℝ) * √(α:ℝ) * (v0 P - (1 - (α:ℝ))) ≤
            (τ:ℝ) * √(α:ℝ) * (√(α:ℝ) * (1 + 8 * (Real.exp 1 + 1))) := hv
          linarith
      _ = (√(α:ℝ) * √(α:ℝ)) * τ * (1 + 8 * (Real.exp 1 + 1)) + √(8 / η) * (α * τ) + α * τ := by
          ring
      _ = α * τ * g := by rw [hsq, hgdef]; ring
  obtain ⟨q, hq, hqv⟩ := hpath f hf hb
  rw [flags_marks f] at hq
  have hne : passage (frames f) (marks (flags f)) 0 r x 0 ≠ ⊥ :=
    ne_bot_of_le_ne_bot WithBot.coe_ne_bot hq
  obtain ⟨q', hq'⟩ := WithBot.ne_bot_iff_exists.mp hne
  refine ⟨q', hq'.symm, ?_⟩
  have hqq : (q:ℝ) ≤ q' := by
    rw [← hq'] at hq; exact_mod_cast hq
  rw [add_mul]
  linarith

end TetrominoDeposition.Mix.Edge
