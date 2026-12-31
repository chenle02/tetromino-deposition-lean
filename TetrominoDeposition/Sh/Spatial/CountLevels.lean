/-
Le Chen. D. The largest failed level of one test. Adapted from
Cell/SiteRedrawLevels.site_levels. The two depth tests and their probabilities are unchanged.
The range test is for the square and the recovery uses CountDamage.
-/
module

public import TetrominoDeposition.Sh.Spatial.CountDamage

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Function Set Filter MeasureTheory
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorMoment

open Graphical
open Contacts (continuation)
open AnchorTest (band)
open Cell (ClockField Tag Bits fieldOf clocksOf field_paths region)
open Cell.SpatialTest Cell.BoxRedraw Cell.Competition
open Cell.Redraw (prefixAt)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {ρ₀ : ℝ} {r : Time}

theorem count_levels (hp : PathMaxima) (hs : ScoreMaxima)
    (hc : MarkedClocks 1 μ N (fun _ => full)) {om Cr cr : ℝ}
    (hRange : ∀ (a : Time) (ζ : ℤ) (ρ : ℕ), 1 ≤ ρ → ∃ Ψ : ℕ → Set ClockField,
      (∀ e, IsLocal (box a ((2:ℝ)^e * ρ).toNNReal ζ ((2:ℝ)^e * ρ)) (Ψ e)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        (∀ᵐ ω ∂P, (∃ j : ℤ, |j - ζ| ≤ ρ ∧
            2 * (ρ:ℝ) < |continuation (N ω) a j - continuation (N ω) a ζ|) →
          ∃ e, fieldOf (N ω) full ∈ Ψ e) ∧
        ∀ e, P.real {ω | fieldOf (N ω) full ∈ Ψ e} ≤
          Cr * Real.exp (-(cr * ((2:ℝ)^e * ρ)^(1-om))))
    {t age : Time} (i : ℤ) (h : ℝ) (ζ : ℤ) (hρ : 1 ≤ ρ₀) (m : ℕ)
    (hm : (r:ℝ) - (t-age:Time) ≤ lvRad ρ₀ m) {F : Set ClockField}
    (hF : IsLocal (box r ρ₀.toNNReal ζ ρ₀) F) :
    ∃ Φ : ℕ → Set ClockField, Φ 0 = F ∧ (∀ J, MeasurableSet (Φ J)) ∧
      (∀ J, μ {w | clocksOf N (fun _ => full) w ∈ Φ (J+1)} ≤
        5 * ((J+2 : ℕ) : ℝ≥0∞) *
            ((sitesIn ζ (lvRad ρ₀ J)).card * ENNReal.ofReal (Real.exp (-lvRad ρ₀ J))) +
          ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
            ENNReal.ofReal (Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide ρ₀ j)^(1-om))))) ∧
      ∀ J j l : ℕ,
        2 * (lvDepth ρ₀ (max J m) + 1) ≤ l →
        (sitesIn ζ (lvRad ρ₀ J)).card * (2 * (lvDepth ρ₀ (max J m) + 1)) ≤ l →
        ∫⁻ w, (Φ J ∩ {x | ∀ J', J < J' → x ∉ Φ J'}).indicator
            (witnessWeight t age h 0 j i) (clocksOf N (fun _ => full) w) ∂μ ≤
          2 * (μ {w | clocksOf N (fun _ => full) w ∈ Φ J} *
            ∫⁻ w, witnessWeight t age (h + lvLoss ρ₀ J) l j i (clocksOf N (fun _ => full) w) ∂μ) := by
  let M : Ω → Bits := fun _ => full
  let s := t-age
  choose Ψ hΨl hΨp using fun J : ℕ => hRange (lvBot r ρ₀ J) ζ (lvWide ρ₀ J) (lvWide_one ρ₀ J)
  let A : ℕ → Tag → Set Time := fun J => box r (lvRad ρ₀ J).toNNReal ζ (lvRad ρ₀ J)
  let Sx : ℕ → Finset ℤ := fun J => sitesIn ζ (lvRad ρ₀ J)
  let Λ₀ : ℕ → Finset ℤ := fun J => sitesIn ζ (lvRad ρ₀ J + 4 * ((lvDepth ρ₀ J + 1 : ℕ) : ℝ))
  let D : ℕ → Set ClockField := fun J =>
    deepSet (Sx J) (lvDepth ρ₀ J + 1) (lvBot r ρ₀ J) r (Λ₀ J) (A (J+1))
  -- the displacement from the box up to the observation
  let E : ℕ → Set ClockField := fun J =>
    deepSet (Sx J) (lvDepth ρ₀ (max J m) + 1) (min s r) r (Λ₀ (max J m)) (A (max J m + 1))
  let Rk : ℕ → Set ClockField := fun J =>
    quarterSet μ N M (Sx J : Set ℤ) (lvBot r ρ₀ J) r (Sx (J+1) : Set ℤ) (lvBot r ρ₀ (J+1)) r (D J)
  let Re : ℕ → Set ClockField := fun J =>
    quarterSet μ N M (Sx J : Set ℤ) (lvBot r ρ₀ J) r (Sx (max J m + 1) : Set ℤ)
      (lvBot r ρ₀ (max J m + 1)) r (E J)
  let Φ : ℕ → Set ClockField := fun J => Nat.casesOn J F fun J =>
    (D J ∪ Rk J ∪ ⋃ j ∈ Finset.range J, ⋃ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), Ψ j e) ∪
      ⋃ j ∈ Finset.range (J+1), ⋃ _ : max j m = J, E j ∪ Re j
  have hΦs : ∀ J, Φ (J+1) =
      (D J ∪ Rk J ∪ ⋃ j ∈ Finset.range J, ⋃ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), Ψ j e) ∪
        ⋃ j ∈ Finset.range (J+1), ⋃ _ : max j m = J, E j ∪ Re j := fun _ => rfl
  have pos : ∀ J, 0 ≤ lvRad ρ₀ J := fun J => by have := lvRad_one hρ J; linarith
  have har : ∀ J, lvBot r ρ₀ J ≤ r := fun J => lvBot_le r ρ₀ J
  have hA_eq : ∀ J, A J = strip (Sx J : Set ℤ) (lvBot r ρ₀ J) r := fun J => box_strip _ _ _ _
  -- the boxes of the two tests
  have hA : ∀ J, ∀ p : Tag, p.1 ∈ Λ₀ J → Ioc (lvBot r ρ₀ J) r ⊆ A (J+1) p := by
    intro J p hp v hv
    exact ⟨(mem_sitesIn.1 hp).trans (lv_fit hρ J),(lvBot_anti r hρ J).trans_lt hv.1,hv.2⟩
  have hAE : ∀ J, ∀ p : Tag, p.1 ∈ Λ₀ (max J m) → Ioc (min s r) r ⊆ A (max J m + 1) p := by
    intro J p hp v hv
    refine ⟨(mem_sitesIn.1 hp).trans (lv_fit hρ _),lt_of_le_of_lt (le_min ?_ (har _)) hv.1,hv.2⟩
    exact lvBot_below hρ (hm.trans (lvRad_mono hρ (by omega)))
  have hΛ₀ : ∀ J, ∀ i ∈ Sx J, Finset.Icc (i - 4*((lvDepth ρ₀ J + 1 : ℕ) : ℤ))
      (i + 4*((lvDepth ρ₀ J + 1 : ℕ) : ℤ)) ⊆ Λ₀ J := by
    intro J i hi j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.1 hj
    have h₁' : (i:ℝ) - 4*((lvDepth ρ₀ J + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast h₁
    have h₂' : (j:ℝ) ≤ i + 4*((lvDepth ρ₀ J + 1 : ℕ) : ℝ) := by exact_mod_cast h₂
    have hi' := abs_le.1 (mem_sitesIn.1 hi)
    refine mem_sitesIn.2 (abs_le.2 ⟨?_,?_⟩) <;> linarith [hi'.1, hi'.2]
  have hSx : ∀ {J J'}, J ≤ J' → Sx J ⊆ Sx J' := fun hJ => sitesIn_mono ζ (lvRad_mono hρ hJ)
  have hΛE : ∀ J, ∀ i ∈ Sx J, Finset.Icc (i - 4*((lvDepth ρ₀ (max J m) + 1 : ℕ) : ℤ))
      (i + 4*((lvDepth ρ₀ (max J m) + 1 : ℕ) : ℤ)) ⊆ Λ₀ (max J m) :=
    fun J i hi => hΛ₀ _ i (hSx (le_max_left J m) hi)
  have hDl : ∀ J, IsLocal (A (J+1)) (D J) := fun J => deepSet_local _ _ _ _ _ _
  have hEl : ∀ J, IsLocal (A (max J m + 1)) (E J) := fun J => deepSet_local _ _ _ _ _ _
  have hDm : ∀ J, MeasurableSet (D J) := fun J => IsLocal.measurableSet (hDl J)
  have hEm : ∀ J, MeasurableSet (E J) := fun J => IsLocal.measurableSet (hEl J)
  have hDs : ∀ J, IsLocal (strip (Sx (J+1) : Set ℤ) (lvBot r ρ₀ (J+1)) r) (D J) := fun J => by
    rw [← hA_eq]; exact hDl J
  have hEs : ∀ J, IsLocal (strip (Sx (max J m + 1) : Set ℤ) (lvBot r ρ₀ (max J m + 1)) r) (E J) :=
    fun J => by rw [← hA_eq]; exact hEl J
  have hRl : ∀ J, IsLocal (A (J+1)) (Rk J) := fun J => by
    rw [hA_eq]; exact quarterSet_local hc _ _ _ _ _ _ (hDm J)
  have hRel : ∀ J, IsLocal (A (max J m + 1)) (Re J) := fun J => by
    rw [hA_eq]; exact quarterSet_local hc _ _ _ _ _ _ (hEm J)
  have hΨA : ∀ j e, IsLocal (A (j + (e/9 + 2))) (Ψ j e) := by
    intro j e
    refine (hΨl j e).mono (box_sub ((le_add_of_nonneg_left (pos j)).trans (lv_far hρ j e))
      (har j) ?_)
    change r - (lvRad ρ₀ (j + (e/9 + 2))).toNNReal ≤
      r - (lvRad ρ₀ j).toNNReal - ((2:ℝ)^e * lvWide ρ₀ j).toNNReal
    rw [tsub_tsub, ← Real.toNNReal_add (pos j) (by positivity)]
    exact tsub_le_tsub_left (Real.toNNReal_le_toNNReal (lv_far hρ j e)) r
  have hΨin : ∀ j e, Ψ j e ⊆ Φ (j + (e/9 + 2)) := by
    intro j e x hx
    have e₁ : j + (e/9 + 2) = (j + e/9 + 1) + 1 := by omega
    rw [e₁, hΦs]
    exact Or.inl (Or.inr (mem_biUnion (Finset.mem_range.2 (by omega))
      (mem_biUnion (Finset.mem_Ico.2 ⟨by omega,by omega⟩) hx)))
  have hEin : ∀ j, E j ∪ Re j ⊆ Φ (max j m + 1) := by
    intro j x hx
    rw [hΦs]
    exact Or.inr (mem_biUnion (Finset.mem_range.2 (by omega)) (mem_iUnion.2 ⟨rfl,hx⟩))
  have hΦl : ∀ J, IsLocal (A J) (Φ J) := by
    intro J
    cases J with
    | zero =>
      have e₀ : lvRad ρ₀ 0 = ρ₀ := by simp [lvRad]
      change IsLocal (box r (lvRad ρ₀ 0).toNNReal ζ (lvRad ρ₀ 0)) F
      rw [e₀]; exact hF
    | succ J =>
      rw [hΦs]
      refine (((hDl J).union (hRl J)).union (IsLocal.iUnion fun j => isLocal_iUnion_prop fun hj =>
        IsLocal.iUnion fun e => isLocal_iUnion_prop fun he => ?_)).union
        (IsLocal.iUnion fun j => isLocal_iUnion_prop fun _ => isLocal_iUnion_prop fun e => ?_)
      · have e₁ : j + (e/9 + 2) = J + 1 := by
          have := Finset.mem_range.1 hj
          have := Finset.mem_Ico.1 he
          omega
        rw [← e₁]; exact hΨA j e
      · rw [← e]; exact (hEl j).union (hRel j)
  refine ⟨Φ,rfl,fun J => IsLocal.measurableSet (hΦl J),fun J => ?_,fun J j l hl hd => ?_⟩
  · -- the chance of the failures recorded at level J+1
    let X : ℝ≥0∞ := (sitesIn ζ (lvRad ρ₀ J)).card * ENNReal.ofReal (Real.exp (-lvRad ρ₀ J))
    have pos' : ∀ J, 0 < lvRad ρ₀ J := fun J => by have := lvRad_one hρ J; linarith
    have hK : ∀ J, 73 * lvRad ρ₀ J ≤ ((lvDepth ρ₀ J + 1 : ℕ) : ℝ) := by
      intro J
      have := Nat.le_ceil (73 * lvRad ρ₀ J)
      push_cast
      unfold lvDepth
      linarith
    have five : (5:ℝ≥0∞) = 1 + 4 := by norm_num
    have d₁ : μ {w | clocksOf N M w ∈ D J} ≤ X :=
      deepSet_prob hc (har J) (hA J) (hΛ₀ J) (lvBot_span r hρ J) (pos' J) (hK J)
    have d₂ : μ {w | clocksOf N M w ∈ Rk J} ≤ 4 * μ {w | clocksOf N M w ∈ D J} :=
      quarter_prob hc (har J) (har (J+1)) (fun p _ v hv => hv.2.2) (hDs J)
    have d₃ : μ {w | clocksOf N M w ∈
        ⋃ j ∈ Finset.range J, ⋃ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), Ψ j e} ≤
        ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
          ENNReal.ofReal (Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide ρ₀ j)^(1-om)))) := by
      have e₁ : {w | clocksOf N M w ∈
          ⋃ j ∈ Finset.range J, ⋃ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), Ψ j e} =
          ⋃ j ∈ Finset.range J, ⋃ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
            {w | clocksOf N M w ∈ Ψ j e} := by
        ext w
        simp only [mem_ofPred_eq, mem_iUnion]
      rw [e₁]
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun e _ => ?_))
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal ((hΨp j Ω μ N hc.1).2 e)
    have d₄ : ∀ j, max j m = J → μ {w | clocksOf N M w ∈ E j ∪ Re j} ≤ 5 * X := by
      intro j e
      have hT : (r:ℝ) - (min s r : Time) ≤ lvRad ρ₀ (max j m) := by
        rcases le_total s r with g | g
        · rw [min_eq_left g]; exact hm.trans (lvRad_mono hρ (le_max_right _ _))
        · rw [min_eq_right g, sub_self]; exact pos _
      have f₁ : μ {w | clocksOf N M w ∈ E j} ≤ X := by
        refine (deepSet_prob hc (min_le_right s r) (hAE j) (hΛE j) hT (pos' _) (hK _)).trans ?_
        rw [e]
        exact mul_le_mul' (Nat.cast_le.2 (Finset.card_le_card (hSx (by omega)))) le_rfl
      have f₂ : μ {w | clocksOf N M w ∈ Re j} ≤ 4 * μ {w | clocksOf N M w ∈ E j} :=
        quarter_prob hc (har j) (har (max j m + 1)) (fun p _ v hv => hv.2.2) (hEs j)
      calc _ ≤ μ {w | clocksOf N M w ∈ E j} + μ {w | clocksOf N M w ∈ Re j} := measure_union_le _ _
        _ ≤ X + 4 * X := add_le_add f₁ (f₂.trans (mul_le_mul' le_rfl f₁))
        _ = 5 * X := by rw [five, add_mul, one_mul]
    have d₅ : μ {w | clocksOf N M w ∈ ⋃ j ∈ Finset.range (J+1), ⋃ _ : max j m = J, E j ∪ Re j} ≤
        ((J+1 : ℕ) : ℝ≥0∞) * (5 * X) := by
      have e₁ : {w | clocksOf N M w ∈ ⋃ j ∈ Finset.range (J+1), ⋃ _ : max j m = J, E j ∪ Re j} =
          ⋃ j ∈ Finset.range (J+1), {w | max j m = J ∧ clocksOf N M w ∈ E j ∪ Re j} := by
        ext w
        simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
      rw [e₁]
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
        (g := fun _ => 5 * X) fun j _ => ?_).trans_eq ?_)
      · by_cases e : max j m = J
        · have sub : {w | max j m = J ∧ clocksOf N M w ∈ E j ∪ Re j} ⊆
              {w | clocksOf N M w ∈ E j ∪ Re j} := fun _ hw => hw.2
          exact (measure_mono sub).trans (d₄ j e)
        · have e₂ : {w | max j m = J ∧ clocksOf N M w ∈ E j ∪ Re j} = ∅ := by
            ext w
            simp only [e, false_and, mem_ofPred_eq, mem_empty_iff_false]
          rw [e₂, measure_empty]
          exact zero_le
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hΦs]
    calc _ ≤ (μ {w | clocksOf N M w ∈ D J} + μ {w | clocksOf N M w ∈ Rk J} +
          μ {w | clocksOf N M w ∈
            ⋃ j ∈ Finset.range J, ⋃ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), Ψ j e}) +
          μ {w | clocksOf N M w ∈ ⋃ j ∈ Finset.range (J+1), ⋃ _ : max j m = J, E j ∪ Re j} :=
          (measure_union_le ({w | clocksOf N M w ∈ D J} ∪ {w | clocksOf N M w ∈ Rk J} ∪
            {w | clocksOf N M w ∈
              ⋃ j ∈ Finset.range J, ⋃ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), Ψ j e})
            {w | clocksOf N M w ∈ ⋃ j ∈ Finset.range (J+1), ⋃ _ : max j m = J, E j ∪ Re j}).trans
            (add_le_add ((measure_union_le _ _).trans
              (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
      _ ≤ (X + 4 * X + ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
            ENNReal.ofReal (Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide ρ₀ j)^(1-om))))) +
          ((J+1 : ℕ) : ℝ≥0∞) * (5 * X) :=
          add_le_add (add_le_add (add_le_add d₁ (d₂.trans (mul_le_mul' le_rfl d₁))) d₃) d₅
      _ = 5 * ((J+2 : ℕ) : ℝ≥0∞) * X + _ := by push_cast; ring
  · -- the redraw at the largest failed level
    let Q : Set ClockField :=
      ({x | redrawChance μ N M (Sx J : Set ℤ) (lvBot r ρ₀ J) r (D J) x ≤ 1/4} ∩
        {x | redrawChance μ N M (Sx J : Set ℤ) (lvBot r ρ₀ J) r (E J) x ≤ 1/4}) ∩
      ((D J)ᶜ ∩ (E J)ᶜ) ∩ ⋂ e, (Ψ J e)ᶜ
    have hQ : MeasurableSet Q :=
      (((measurableSet_le (redrawChance_meas hc _ _ _ (hDm J)) measurable_const).inter
        (measurableSet_le (redrawChance_meas hc _ _ _ (hEm J)) measurable_const)).inter
        ((hDm J).compl.inter (hEm J).compl)).inter
        (MeasurableSet.iInter fun e => (IsLocal.measurableSet (hΨl J e)).compl)
    have hΦJ : IsLocal (strip (Sx J : Set ℤ) (lvBot r ρ₀ J) r) (Φ J) := by
      rw [← hA_eq]; exact hΦl J
    have inc : ∀ᵐ w ∂μ, (Φ J ∩ {x | ∀ J', J < J' → x ∉ Φ J'}).indicator
        (witnessWeight t age h 0 j i) (clocksOf N M w) ≤
        (Φ J ∩ Q).indicator (witnessWeight t age h 0 j i) (clocksOf N M w) := by
      filter_upwards [field_paths hc] with w hw
      rcases em (clocksOf N M w ∈ Φ J ∩ {x : ClockField | ∀ J' : ℕ, J < J' → x ∉ Φ J'}) with g | g
      · have g₀ := g
        obtain ⟨gΦ,gno⟩ := g
        have n₁ : clocksOf N M w ∉ Φ (J+1) := gno (J+1) (Nat.lt_succ_self J)
        rw [hΦs] at n₁
        have n₂ : clocksOf N M w ∉ E J ∪ Re J := fun g => gno (max J m + 1) (by omega) (hEin J g)
        have q₁ : redrawChance μ N M (Sx J : Set ℤ) (lvBot r ρ₀ J) r (D J) (clocksOf N M w) ≤ 1/4 := by
          by_contra gc
          refine n₁ (Or.inl (Or.inl (Or.inr ?_)))
          change (1/4 : ℝ≥0∞) < redrawChance μ N M (Sx J : Set ℤ) (lvBot r ρ₀ J) r (D J)
            (boxField (lvBot r ρ₀ (J+1)) r
              (region (strip (Sx (J+1) : Set ℤ) (lvBot r ρ₀ (J+1)) r) (clocksOf N M w)))
          rw [redrawChance_inside hc (har J) (har (J+1)) (fun p _ v hv => hv.2.2) (hDs J) hw]
          exact not_le.1 gc
        have q₂ : redrawChance μ N M (Sx J : Set ℤ) (lvBot r ρ₀ J) r (E J) (clocksOf N M w) ≤ 1/4 := by
          by_contra gc
          refine n₂ (Or.inr ?_)
          change (1/4 : ℝ≥0∞) < redrawChance μ N M (Sx J : Set ℤ) (lvBot r ρ₀ J) r (E J)
            (boxField (lvBot r ρ₀ (max J m + 1)) r
              (region (strip (Sx (max J m + 1) : Set ℤ) (lvBot r ρ₀ (max J m + 1)) r)
                (clocksOf N M w)))
          rw [redrawChance_inside hc (har J) (har (max J m + 1)) (fun p _ v hv => hv.2.2) (hEs J) hw]
          exact not_le.1 gc
        have gQ : clocksOf N M w ∈ Φ J ∩ Q :=
          ⟨gΦ,⟨⟨q₁,q₂⟩,fun gD => n₁ (Or.inl (Or.inl (Or.inl gD))),fun gE => n₂ (Or.inl gE)⟩,
            mem_iInter.2 fun e ge => gno (J + (e/9 + 2)) (by omega) (hΨin J e ge)⟩
        rw [indicator_of_mem g₀, indicator_of_mem gQ]
      · rw [indicator_of_notMem g]
        exact zero_le
    -- on these requirements a shallow redraw does not lower the weight
    have step : ∀ᵐ w ∂(μ.prod μ), clocksOf N M w.1 ∈ Q →
        redraw (Sx J : Set ℤ) (lvBot r ρ₀ J) r (clocksOf N M w.1) (clocksOf N M w.2) ∉ D J ∪ E J →
        witnessWeight t age h 0 j i (clocksOf N M w.1) ≤
          witnessWeight t age (h + lvLoss ρ₀ J) l j i
            (redraw (Sx J : Set ℤ) (lvBot r ρ₀ J) r (clocksOf N M w.1) (clocksOf N M w.2)) := by
      have g₁ : ∀ᵐ w ∂(μ.prod μ), good (N w.1) :=
        Measure.quasiMeasurePreserving_fst.ae (depth_and_good hc.1).2
      have g₂ : ∀ᵐ w ∂(μ.prod μ), (∃ j : ℤ, |j - ζ| ≤ (lvWide ρ₀ J : ℤ) ∧
          2 * (lvWide ρ₀ J : ℝ) < |continuation (N w.1) (lvBot r ρ₀ J) j -
            continuation (N w.1) (lvBot r ρ₀ J) ζ|) →
          ∃ e, fieldOf (N w.1) (M w.1) ∈ Ψ J e :=
        Measure.quasiMeasurePreserving_fst.ae (hΨp J Ω μ N hc.1).1
      have g₃ : ∀ᵐ w ∂(μ.prod μ), regular (N w.2) :=
        Measure.quasiMeasurePreserving_snd.ae (regular_ae hc.1)
      filter_upwards [g₁,g₂,g₃,Cell.Slab.redraw_real hc (Sx J : Set ℤ) (har J) r]
        with w hn hrange ho hreal gQ gD
      obtain ⟨n,B,hnew,_,he⟩ := hreal
      have quiet : ∀ x : ℤ, |x-ζ| ≤ (lvWide ρ₀ J:ℤ) →
          |continuation (N w.1) (lvBot r ρ₀ J) x - continuation (N w.1) (lvBot r ρ₀ J) ζ| ≤
            2 * (lvWide ρ₀ J:ℝ) := by
        intro x hx
        by_contra g
        obtain ⟨e,hx'⟩ := hrange ⟨x,hx,not_le.mp g⟩
        exact mem_iInter.mp gQ.2 e hx'
      have ch := box_change hn.1 ho (har J) ζ (lvRad ρ₀ J)
      change redraw (sitesIn ζ (lvRad ρ₀ J) : Set ℤ) (lvBot r ρ₀ J) r
        (fieldOf (N w.1) full) (fieldOf (N w.2) full) = fieldOf n B at he
      rw [he,countsOf_field hnew.1] at ch
      change redraw (Sx J : Set ℤ) (lvBot r ρ₀ J) r (clocksOf N M w.1) (clocksOf N M w.2) =
        fieldOf n B at he
      rw [he] at gD ⊢
      exact damage hp hs hn hnew B ch (hA J) (hΛ₀ J) (hAE J) (hΛE J)
        gQ.1.2.1 (fun g => gD (.inl g)) gQ.1.2.2 (fun g => gD (.inr g)) quiet hl hd
    exact (lintegral_mono_ae inc).trans
      (level_weight hc (har J) weight_meas weight_meas hQ ((hDm J).union (hEm J)) hΦJ
        (fun x hx => chance_union hx.1.1.1 hx.1.1.2) step)

end TetrominoDeposition.Sh.AnchorMoment
