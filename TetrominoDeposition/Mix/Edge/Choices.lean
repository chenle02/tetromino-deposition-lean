/-
Le Chen. The edge, module 5: L:power-edge-choices with constants
chosen before the fraction. The second moment of a choice is of the order (α l)², the
square of the sticky duration.
-/
module

public import TetrominoDeposition.Mix.Edge.Box
public import TetrominoDeposition.Cell.Edge.TwoChoices

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace TetrominoDeposition.Mix.Edge

open Graphical Cell Chord Cell.Edge

/-- L:power-edge-choices, the right choice. -/
theorem two_choices :
    ∃ C r₀ : ℝ, 0 < C ∧ 1 ≤ r₀ ∧ ∀ (α : unitInterval) (P : Measure Film)
      [IsProbabilityMeasure P] (ε K T : ℝ), Triple α P ε K T → ∀ l : Time,
      r₀ ≤ (α:ℝ) * l → (α:ℝ) * l ≤ T →
      ∃ χ R : Film → ℤ, Measurable χ ∧ Measurable R ∧
        (∀ᵐ f ∂P, passage (frames f) f.val.2 0 l (χ (early l f)) 0 = ↑(R (early l f))) ∧
        Integrable (fun f => (χ (early l f) : ℝ)) P ∧
        Integrable (fun f => (χ (early l f) : ℝ) ^ 2) P ∧
        Integrable (fun f => max ((l:ℝ) * v0 P - R (early l f)) 0) P ∧
        (α:ℝ) * l / 2 ≤ ∫ f, (χ (early l f) : ℝ) ∂P ∧
        ∫ f, (χ (early l f) : ℝ) ∂P ≤ (α:ℝ) * l + C ∧
        ∫ f, (χ (early l f) : ℝ) ^ 2 ∂P ≤ C * ((α:ℝ) * l) ^ 2 ∧
        ∫ f, max ((l:ℝ) * v0 P - R (early l f)) 0 ∂P ≤ C * Mu α K l := by
  set ϱ : ℝ := 1 / 32 with hϱdef
  have hϱ0 : 0 < ϱ := by norm_num [ϱ]
  obtain ⟨Cρ, r₀, hCρ, hr₀, hbox⟩ := box_reach hϱ0
  refine ⟨Cρ + 70, r₀, by linarith, hr₀, fun α P _ ε K T E l hl hT => ?_⟩
  have hα := E.pos
  have hc := E.clocks
  have hαl : 1 ≤ (α:ℝ) * l := hr₀.trans hl
  have h1 : (1:ℝ) ≤ l := Triple.time_ge hαl
  have hl0 : (0:ℝ) < l := by linarith
  set M := Mu α K l with hMdef
  have hM : 0 < M := E.scale_pos (by linarith)
  set Cs : ℝ := Cρ + 4 with hCsdef
  set D : ℝ := 4 / 5 * ((α:ℝ) * l) with hDdef
  set c : ℝ := l * v0 P - Cs * M with hcdef
  have hgood : ∀ᵐ ω ∂P, readyFilm ω := film_ready hc
  have hgm : Measurable fun ω => early l ω := (early_meas l)
  refine ⟨fun G => (choice l D c G).1, fun G => (choice l D c G).2,
    measurable_fst.comp (choice_meas l D c), measurable_snd.comp (choice_meas l D c),
    (film_ready hc).mono fun f hf => choice_passage hf l D c, ?_⟩
  set X : Film → ℝ := fun f => ((choice l D c (early l f)).1 : ℝ)
  set S : Film → ℝ := fun f => max ((l:ℝ) * v0 P - ((choice l D c (early l f)).2 : ℝ)) 0
  have hrr : ((fraction α * (l - 0) : ℝ≥0) : ℝ) = (α:ℝ) * l := by
    rw [tsub_zero, NNReal.coe_mul]; rfl
  obtain ⟨hLe, hLE, hLi, -, hL2i, hL2⟩ :=
    pois_facts (outward_law hc (show (0:Time) ≤ l from zero_le) 0 false) hrr hαl
  obtain ⟨-, -, hRi, hRmean, hR2i, hR2⟩ :=
    pois_facts (outward_law hc (show (0:Time) ≤ l from zero_le) 0 true) hrr hαl
  -- the chosen start lies inside the reach
  have hreach : ∀ᵐ ω ∂P, -((outward false (frames ω) (flags ω) 0 l 0 : ℕ) : ℝ) ≤ X ω ∧
      X ω ≤ ((outward true (frames ω) (flags ω) 0 l 0 : ℕ) : ℝ) := by
    filter_upwards [hgood] with ω hf
    have hv2 : ω.val.2 = marks (flags ω) := flags_marks ω
    have hp := choice_passage hf l D c
    rw [hv2] at hp
    have hne : canReach (frames ω) (flags ω) 0 l (choice l D c (early l ω)).1 0 := by
      show passage (frames ω) (marks (flags ω)) 0 l _ 0 ≠ ⊥
      rw [hp]; exact WithBot.coe_ne_bot
    obtain ⟨e1, e2⟩ := (reach_interval hf.1 (zero_le (a := l))).mp hne
    have e1' := (Int.cast_le (R := ℝ)).mpr e1
    have e2' := (Int.cast_le (R := ℝ)).mpr e2
    push_cast at e1' e2'
    show _ ≤ ((choice l D c (early l ω)).1 : ℝ) ∧ ((choice l D c (early l ω)).1 : ℝ) ≤ _
    constructor <;> linarith
  have hXmeas : Measurable X :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (measurable_fst.comp ((choice_meas l D c).comp hgm))
  have hRL1 : Integrable (fun ω => ((outward true (frames ω) (flags ω) 0 l 0 : ℕ) : ℝ) +
      ((outward false (frames ω) (flags ω) 0 l 0 : ℕ) : ℝ)) P := hRi.add hLi
  have hRL2 : Integrable (fun ω => ((outward true (frames ω) (flags ω) 0 l 0 : ℕ) : ℝ) ^ 2 +
      ((outward false (frames ω) (flags ω) 0 l 0 : ℕ) : ℝ) ^ 2) P := hR2i.add hL2i
  have hXi : Integrable X P := hRL1.mono' hXmeas.aestronglyMeasurable (by
    filter_upwards [hreach] with ω ⟨ha, hb⟩
    have h0 := Nat.cast_nonneg (α := ℝ) (outward false (frames ω) (flags ω) 0 l 0)
    have h0' := Nat.cast_nonneg (α := ℝ) (outward true (frames ω) (flags ω) 0 l 0)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)
  have hX2le : ∀ᵐ ω ∂P, X ω ^ 2 ≤ ((outward true (frames ω) (flags ω) 0 l 0 : ℕ) : ℝ) ^ 2 +
      ((outward false (frames ω) (flags ω) 0 l 0 : ℕ) : ℝ) ^ 2 := by
    filter_upwards [hreach] with ω ⟨ha, hb⟩
    have h0 := Nat.cast_nonneg (α := ℝ) (outward false (frames ω) (flags ω) 0 l 0)
    have h0' := Nat.cast_nonneg (α := ℝ) (outward true (frames ω) (flags ω) 0 l 0)
    rcases le_total 0 (X ω) with h | h <;> nlinarith
  have hX2i : Integrable (fun ω => X ω ^ 2) P :=
    hRL2.mono' (hXmeas.pow_const 2).aestronglyMeasurable (by
      filter_upwards [hX2le] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h)
  -- the event of a good pair
  set Aset : Set Film := {G | ∃ x q, goodP l D c G x q} with hAsetdef
  set A : Set Film := {ω | early l ω ∈ Aset} with hAdef
  have hAm : MeasurableSet A := hgm (goodSet_meas l D c)
  have hAD : ∀ ω ∈ A, D ≤ X ω := fun ω hω => (choice_good hω).1
  -- the shortfall
  have hCsM : 0 ≤ Cs * M := mul_nonneg (by linarith) hM.le
  have hS : ∀ᵐ ω ∂P, S ω ≤ Cs * M + Ys P l ω := by
    filter_upwards [hgood] with ω hf
    have hv2 : ω.val.2 = marks (flags ω) := flags_marks ω
    have hY0 := Ys_nonneg P l ω
    show max ((l:ℝ) * v0 P - ((choice l D c (early l ω)).2 : ℝ)) 0 ≤ _
    by_cases hω : ω ∈ A
    · have hcq := (choice_good hω).2.1
      refine max_le ?_ (by linarith)
      linarith
    · have htop := choice_top hf l D c hω
      rw [hv2] at htop
      have hYr : Ys P l ω = max ((l:ℝ) * v0 P -
          lineScore (frames ω) (marks (flags ω)) 0 (initialWindow l) .output 0) 0 := rfl
      refine max_le ?_ (by linarith)
      have := le_max_left ((l:ℝ) * v0 P -
        lineScore (frames ω) (marks (flags ω)) 0 (initialWindow l) .output 0) 0
      linarith
  -- integrability of Y_l, and its mean
  have hYm : AEMeasurable (Ys P l) P :=
    (aemeasurable_const.sub (flat_aemeas hc l 0)).max aemeasurable_const
  have hYle : ∀ ω, |Ys P l ω| ≤ |flat frames flags l 0 ω - l * v0 P| := by
    intro ω
    rw [abs_of_nonneg (Ys_nonneg P l _)]
    refine max_le ?_ (abs_nonneg _)
    rw [abs_sub_comm]; exact le_abs_self _
  have hYint : Integrable (Ys P l) P :=
    (flat_int hc hα l 0).abs.mono' hYm.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hYle ω)
  have hYp : Integrable (fun ω => |Ys P l ω| ^ pe) P :=
    (flat_pow_int hc hα l 0).mono' ((continuous_abs.measurable.comp_aemeasurable hYm).pow_const
      pe).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hYle ω) pe)
  have hmomX : ∫ ω, |Xs P α l ω| ^ pe ∂P ≤ M ^ pe := (E.sizes l hαl hT).1
  have hmomY : ∫ ω, |Ys P l ω| ^ pe ∂P ≤ M ^ pe := (E.sizes l hαl hT).2
  have hYmean : ∫ ω, Ys P l ω ∂P ≤ 2 * M := by
    have hb : Integrable (fun ω => M + |Ys P l ω| ^ pe / M ^ 79) P :=
      (integrable_const M).add (hYp.div_const _)
    have h := integral_mono hYint hb fun ω => le_add_pow (Ys_nonneg P l _) hM
    rw [integral_add (integrable_const _) (hYp.div_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_div] at h
    have e : M ^ pe / M ^ 79 = M := by simp only [pe]; field_simp
    have h2 : (∫ ω, |Ys P l ω| ^ pe ∂P) / M ^ 79 ≤ M ^ pe / M ^ 79 :=
      div_le_div_of_nonneg_right hmomY (by positivity)
    linarith
  -- the probability of a good pair
  have hEX := markov_two (Z := Xs P α l) hM (E.Xs_pow l) hmomX
  have hEY := markov_two (Z := Ys P l) hM hYp hmomY
  have hE0 : P.real {ω | ¬ (readyFilm ω)} = 0 := by
    rw [measureReal_def, ae_iff.mp hgood, ENNReal.toReal_zero]
  have hE1 := hbox α P ε K T E l hl hT (-(⌊ϱ * α * l⌋₊ : ℤ))
  have key := hE1.trans (measureReal_mono (μ := P) (show _ ⊆
      A ∪ {ω | 2 * M ≤ Xs P α l ω} ∪ {ω | 2 * M ≤ Ys P l ω} ∪
        {ω | ¬ (readyFilm ω)} from fun ω hω => by
    by_cases h0 : ¬ (readyFilm ω)
    · exact Or.inr h0
    by_cases hX : 2 * M ≤ Xs P α l ω
    · exact Or.inl (Or.inl (Or.inr hX))
    by_cases hY : 2 * M ≤ Ys P l ω
    · exact Or.inl (Or.inr hY)
    refine Or.inl (Or.inl (Or.inl ?_))
    simp only [not_not, not_le] at h0 hX hY
    have hf := h0
    obtain ⟨y, hy, x, q, hxy, hpq, hq⟩ := hω
    rw [← hMdef] at hq
    have hv2 : ω.val.2 = marks (flags ω) := flags_marks ω
    have hgn : good (frames ω) := hf.1
    have hen : exactDepth (frames ω) := hf.2
    have hrw : passage (frames ω) ω.val.2 0 l = passage (frames ω) (marks (flags ω)) 0 l := by
      rw [hv2]
    rw [Finset.mem_Icc] at hy
    have hy0 : y ≤ 0 := by have := hy.2; omega
    have hn0 : ((⌊ϱ * α * l⌋₊ : ℕ) : ℝ) ≤ ϱ * α * l := Nat.floor_le (by positivity)
    have hϱl : ϱ * α * l ≤ (α:ℝ) * l / 20 := by simp only [ϱ]; linarith
    have hyr : -((α:ℝ) * l / 20) ≤ (y:ℝ) := by
      have h3 : ((-(⌊ϱ * α * l⌋₊ : ℤ) : ℤ) : ℝ) ≤ y := by exact_mod_cast hy.1
      rw [Int.cast_neg, Int.cast_natCast] at h3
      exact (neg_le_neg (hn0.trans hϱl)).trans h3
    have hxy' : (y:ℝ) + 9 / 10 * ((α:ℝ) * l) ≤ x := by
      have e : (0.9 : ℝ) * α * l = 9 / 10 * ((α:ℝ) * l) := by norm_num; ring
      rw [← e]; exact hxy
    have hDx : D ≤ x := by rw [hDdef]; linarith only [hxy', hyr, hαl]
    obtain ⟨⟨xw, qw, hpw, hLw⟩, -⟩ := line_top hgn hen (marks (flags ω)) l 0
    have hYr : Ys P l ω = max ((l:ℝ) * v0 P -
        lineScore (frames ω) (marks (flags ω)) 0 (initialWindow l) .output 0) 0 := rfl
    have hqw : (l:ℝ) * v0 P - 2 * M < qw := by
      have := le_max_left ((l:ℝ) * v0 P -
        lineScore (frames ω) (marks (flags ω)) 0 (initialWindow l) .output 0) 0
      rw [hLw]; linarith only [this, hY, hYr]
    have h2M : 2 * M ≤ Cs * M := by rw [hCsdef, add_mul]; linarith [mul_pos hCρ hM]
    show ∃ x q, goodP l D c (early l ω) x q
    rcases le_or_gt x xw with hle | hlt
    · refine ⟨xw, qw, goodP_of hf (hDx.trans (by exact_mod_cast hle)) ?_
        (by rw [hrw]; exact hpw)⟩
      rw [hcdef]; linarith only [h2M, hqw]
    · obtain ⟨a, c', ea, ec, hsum⟩ := meet_exchange hgn (zero_le (a := l)) hy0 hlt.le hpq hpw
      have hc' := (line_top hgn hen (marks (flags ω)) l y).2 xw c' ec
      have hys : y ∈ sites (age α l) := by
        simp only [sites, Finset.mem_Icc]
        have h4 : ⌊ϱ * α * l⌋₊ ≤ ⌊((age α l : Time) : ℝ)⌋₊ :=
          Nat.floor_mono (by rw [age_coe]; simp only [ϱ]; linarith)
        have h5 := hy.1
        constructor <;> omega
      have hXy : lineScore (frames ω) (marks (flags ω)) y (initialWindow l) .output 0 - l * v0 P ≤
          Xs P α l ω :=
        le_Xs hys ω
      have hs : ((q + qw : ℤ) : ℝ) ≤ ((a + c' : ℤ) : ℝ) := by exact_mod_cast hsum
      push_cast at hs
      refine ⟨x, a, goodP_of hf hDx ?_ (by rw [hrw]; exact ea)⟩
      rw [hcdef, hCsdef, add_mul]; linarith only [hq, hqw, hc', hXy, hs, hX]) (measure_ne_top _ _))
  have u1 := measureReal_union_le (μ := P) (A ∪ {ω | 2 * M ≤ Xs P α l ω} ∪
    {ω | 2 * M ≤ Ys P l ω}) {ω | ¬ (readyFilm ω)}
  have u2 := measureReal_union_le (μ := P) (A ∪ {ω | 2 * M ≤ Xs P α l ω})
    {ω | 2 * M ≤ Ys P l ω}
  have u3 := measureReal_union_le (μ := P) A {ω | 2 * M ≤ Xs P α l ω}
  rw [show (0.99 : ℝ) = 99 / 100 by norm_num] at key
  have hPA : 49 / 50 ≤ P.real A := by linarith
  have hp1 : P.real A ≤ 1 := measureReal_le_one
  -- the integrable shortfall
  have hSm : Measurable S :=
    (measurable_const.sub ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (measurable_snd.comp ((choice_meas l D c).comp hgm)))).max measurable_const
  have hCY : Integrable (fun ω => Cs * M + Ys P l ω) P := (integrable_const _).add hYint
  have hSi : Integrable S P := hCY.mono' hSm.aestronglyMeasurable (by
    filter_upwards [hS] with ω h
    have h0 : 0 ≤ S ω := le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h)
  refine ⟨hXi, hX2i, hSi, ?_, ?_, ?_, ?_⟩
  · -- the mean is at least αl/2
    have hml := mean_lower (P := P) hAm (D := D) (m := 8 * ((α:ℝ) * l)) (r := (α:ℝ) * l)
      (by positivity) hXi hLe (by
        filter_upwards [hreach] with ω h
        exact ⟨hAD ω, h.1⟩)
    have he8 : Real.exp (-(8 * ((α:ℝ) * l)) / ((α:ℝ) * l)) = Real.exp (-8) := by
      congr 1; field_simp
    rw [he8] at hml
    have h6 : Real.exp (-8) * Real.exp 2 ≤ 1 / 54 := by
      rw [← Real.exp_add, show (-8 : ℝ) + 2 = -6 by norm_num, Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) exp_six_ge
    have h7 : (α:ℝ) * l * Real.exp (-8) *
        ∫ ω, Real.exp (((outward false (frames ω) (flags ω) 0 l 0 : ℕ) : ℝ) / ((α:ℝ) * l)) ∂P ≤
          (α:ℝ) * l / 54 := by
      calc _ ≤ (α:ℝ) * l * Real.exp (-8) * Real.exp 2 :=
            mul_le_mul_of_nonneg_left hLE (by positivity)
        _ = (α:ℝ) * l * (Real.exp (-8) * Real.exp 2) := by ring
        _ ≤ (α:ℝ) * l * (1 / 54) := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = (α:ℝ) * l / 54 := by ring
    have hD0 : 0 ≤ D := by positivity
    have h8 : D * (49 / 50) ≤ D * P.real A := mul_le_mul_of_nonneg_left hPA hD0
    have h9 : 8 * ((α:ℝ) * l) * (1 - P.real A) ≤ 8 * ((α:ℝ) * l) * (1 / 50) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hr0 : 0 ≤ (α:ℝ) * l := by positivity
    linarith
  · -- the mean is at most αl + C
    have h := integral_mono_ae hXi hRi (by filter_upwards [hreach] with ω h; exact h.2)
    linarith
  · -- the second moment
    have h := integral_mono_ae hX2i hRL2 hX2le
    rw [integral_add hR2i hL2i] at h
    have e : (Cρ + 70) * ((α:ℝ) * l) ^ 2 =
        Cρ * ((α:ℝ) * l) ^ 2 + 70 * ((α:ℝ) * l) ^ 2 := by ring
    have hR2' : ∫ ω, ((outward true (frames ω) (flags ω) 0 l 0 : ℕ) : ℝ) ^ 2 ∂P ≤
        16 * ((α:ℝ) * l) ^ 2 := hR2
    have hL2' : ∫ ω, ((outward false (frames ω) (flags ω) 0 l 0 : ℕ) : ℝ) ^ 2 ∂P ≤
        16 * ((α:ℝ) * l) ^ 2 := hL2
    rw [e]
    refine (h.trans (add_le_add hR2' hL2')).trans ?_
    linarith [sq_nonneg ((α:ℝ) * l), mul_nonneg hCρ.le (sq_nonneg ((α:ℝ) * l))]
  · -- the shortfall
    have h := integral_mono_ae hSi hCY hS
    rw [integral_add (integrable_const _) hYint, integral_const, probReal_univ, smul_eq_mul,
      one_mul] at h
    have hCM : 0 ≤ Cρ * M := mul_nonneg hCρ.le hM.le
    have e1 : Cs * M = Cρ * M + 4 * M := by rw [hCsdef]; ring
    have e2 : (Cρ + 70) * M = Cρ * M + 70 * M := by ring
    rw [e2]
    refine h.trans ?_
    linarith

/-- L:power-edge-choices, the left choice, by reflection of films. -/
theorem two_choices_left :
    ∃ C r₀ : ℝ, 0 < C ∧ 1 ≤ r₀ ∧ ∀ (α : unitInterval) (P : Measure Film)
      [IsProbabilityMeasure P] (ε K T : ℝ), Triple α P ε K T → ∀ l : Time,
      r₀ ≤ (α:ℝ) * l → (α:ℝ) * l ≤ T →
      ∃ χ R : Film → ℤ, Measurable χ ∧ Measurable R ∧
        (∀ᵐ f ∂P, passage (frames f) f.val.2 0 l (χ (early l f)) 0 = ↑(R (early l f))) ∧
        Integrable (fun f => (χ (early l f) : ℝ)) P ∧
        Integrable (fun f => (χ (early l f) : ℝ) ^ 2) P ∧
        Integrable (fun f => max ((l:ℝ) * v0 P - R (early l f)) 0) P ∧
        ∫ f, (χ (early l f) : ℝ) ∂P ≤ -((α:ℝ) * l / 2) ∧
        -((α:ℝ) * l + C) ≤ ∫ f, (χ (early l f) : ℝ) ∂P ∧
        ∫ f, (χ (early l f) : ℝ) ^ 2 ∂P ≤ C * ((α:ℝ) * l) ^ 2 ∧
        ∫ f, max ((l:ℝ) * v0 P - R (early l f)) 0 ∂P ≤ C * Mu α K l := by
  obtain ⟨C, r₀, hC, hr₀, h⟩ := two_choices
  refine ⟨C, r₀, hC, hr₀, fun α P _ ε K T E l hl hT => ?_⟩
  obtain ⟨χ, R, hχ, hR, hae, hXi, hX2i, hSi, hlo, hup, hsq, hsh⟩ := h α P ε K T E l hl hT
  have hfl := flip_mp E.clocks
  have hΦ : Measurable fun f => (χ (early l f) : ℝ) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (hχ.comp (early_meas l))
  have hΨ : Measurable fun f => max ((l:ℝ) * v0 P - R (early l f)) 0 :=
    (measurable_const.sub ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (hR.comp (early_meas l)))).max measurable_const
  obtain ⟨e1, i1⟩ := transfer hfl (MeasurePreserving.id P) hΦ
  obtain ⟨e2, i2⟩ := transfer hfl (MeasurePreserving.id P) (hΦ.pow_const 2)
  obtain ⟨e3, i3⟩ := transfer hfl (MeasurePreserving.id P) hΨ
  have hx : ∀ f, ((-χ (flipFilm (early l f)) : ℤ) : ℝ) =
      -((χ (early l (flipFilm f)) : ℤ) : ℝ) := fun f => by rw [flip_early, Int.cast_neg]
  have hr : ∀ f, R (flipFilm (early l f)) = R (early l (flipFilm f)) := fun f => by
    rw [flip_early]
  refine ⟨fun G => -χ (flipFilm G), fun G => R (flipFilm G),
    (measurable_of_countable (fun z : ℤ => -z)).comp (hχ.comp flipFilm_meas),
    hR.comp flipFilm_meas, ?_, ?_⟩
  · filter_upwards [hfl.quasiMeasurePreserving.ae hae] with f hf
    rw [flip_early, flip_passage, neg_zero] at hf
    exact hf
  simp only [hx, hr, neg_sq, integral_neg]
  simp only [id] at e1 e2 e3 i1 i2 i3
  refine ⟨(i1.mpr hXi).neg, i2.mpr hX2i, i3.mpr hSi, ?_, ?_, ?_, ?_⟩
  · rw [e1]; linarith
  · rw [e1]; linarith
  · rw [e2]; exact hsq
  · rw [e3]; exact hsh

end TetrominoDeposition.Mix.Edge
