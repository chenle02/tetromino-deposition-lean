/-
Le Chen. Site redraw proof, one entry of the list: the redraws at the levels above it, with
the test of the displacement up to the observation, and the cost of a largest failed level
with the count as a weight. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.RedrawLevels
public import TetrominoDeposition.Cell.SiteRedrawWeight
public import TetrominoDeposition.Cell.SiteRedrawBox
public import TetrominoDeposition.Cell.SiteRedrawCount

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open SpatialTest BoxRedraw IncrementSupply Redraw

open scoped Classical ENNReal

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

/-! ### Two tests in one redraw, each with chance at most 1/4 -/

section quarter

variable {S S' : Set ℤ} {a r b₀ t : Time} {D E : Set ClockField}

/-- The fields on which the chance of D after the redraw is more than 1/4, read in the
box S' × (b₀,t]. -/
def quarterSet (μ : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (S : Set ℤ) (a r : Time)
    (S' : Set ℤ) (b₀ t : Time) (D : Set ClockField) : Set ClockField :=
  {x | (1/4 : ℝ≥0∞) < redrawChance μ N M S a r D (boxField b₀ t (region (strip S' b₀ t) x))}

lemma quarterSet_local (h : MarkedClocks α μ N M) (S : Set ℤ) (a r : Time) (S' : Set ℤ)
    (b₀ t : Time) (hD : MeasurableSet D) :
    IsLocal (strip S' b₀ t) (quarterSet μ N M S a r S' b₀ t D) :=
  ⟨{o | (1/4 : ℝ≥0∞) < redrawChance μ N M S a r D (boxField b₀ t o)},
    measurableSet_lt measurable_const ((redrawChance_meas h S a r hD).comp (boxField_meas b₀ t)),rfl⟩

/-- Markov: this has at most four times the chance of D. -/
lemma quarter_prob (h : MarkedClocks α μ N M) (har : a ≤ r) (hbt : b₀ ≤ t)
    (hA : ∀ p : Tag, p.1 ∈ S → strip S' b₀ t p ⊆ Iic r) (hD : IsLocal (strip S' b₀ t) D) :
    μ {w | clocksOf N M w ∈ quarterSet μ N M S a r S' b₀ t D} ≤ 4 * μ {w | clocksOf N M w ∈ D} := by
  have m := clocks_meas h
  have hD' := IsLocal.measurableSet hD
  have mc := (redrawChance_meas h S a r hD').comp m
  have sub : {w | clocksOf N M w ∈ quarterSet μ N M S a r S' b₀ t D} ≤ᵐ[μ]
      {w | (1/4 : ℝ≥0∞) ≤ redrawChance μ N M S a r D (clocksOf N M w)} := by
    filter_upwards [field_paths h] with w hw g
    have g' : (1/4 : ℝ≥0∞) < redrawChance μ N M S a r D
      (boxField b₀ t (region (strip S' b₀ t) (clocksOf N M w))) := g
    rw [redrawChance_inside h har hbt hA hD hw] at g'
    exact g'.le
  have int : ∫⁻ w, redrawChance μ N M S a r D (clocksOf N M w) ∂μ = μ {w | clocksOf N M w ∈ D} := by
    have mR : Measurable fun w : Ω × Ω =>
        redraw S a r (clocksOf N M w.1) (clocksOf N M w.2) :=
      (redraw_meas S a r).comp ((m.comp measurable_fst).prodMk (m.comp measurable_snd))
    rw [← redraw_prob h S har hD']
    exact (Measure.prod_apply (mR hD')).symm
  have int' : ∫⁻ w, (redrawChance μ N M S a r D ∘ clocksOf N M) w ∂μ =
      μ {w | clocksOf N M w ∈ D} := int
  refine (measure_mono_ae sub).trans
    ((meas_ge_le_lintegral_div mc.aemeasurable (by norm_num) (by norm_num)).trans_eq ?_)
  rw [int', ENNReal.div_eq_inv_mul, one_div, inv_inv]

lemma quarters : (1/4 : ℝ≥0∞) + 1/4 = 1/2 := by
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨by norm_num,by norm_num⟩) (by norm_num),
    ENNReal.toReal_add (by norm_num) (by norm_num)]
  norm_num

omit [IsProbabilityMeasure μ] in
lemma chance_union {x : ClockField} (h₁ : redrawChance μ N M S a r D x ≤ 1/4)
    (h₂ : redrawChance μ N M S a r E x ≤ 1/4) : redrawChance μ N M S a r (D ∪ E) x ≤ 1/2 := by
  rw [← quarters]
  exact (measure_union_le {w | redraw S a r x (clocksOf N M w) ∈ D}
    {w | redraw S a r x (clocksOf N M w) ∈ E}).trans (add_le_add h₁ h₂)

end quarter

/-! ### The levels -/

variable {ρ₀ : ℝ}

lemma lvRad_mono (hρ : 1 ≤ ρ₀) {J J' : ℕ} (hJ : J ≤ J') : lvRad ρ₀ J ≤ lvRad ρ₀ J' :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hJ) (by linarith)

lemma lvBot_below {r s : Time} (hρ : 1 ≤ ρ₀) {J : ℕ} (h : (r:ℝ) - s ≤ lvRad ρ₀ J) :
    lvBot r ρ₀ J ≤ s := by
  have h₀ : 0 ≤ lvRad ρ₀ J := by have := lvRad_one hρ J; linarith
  unfold lvBot
  rw [tsub_le_iff_right, ← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ h₀]
  linarith

lemma sitesIn_mono (ζ : ℤ) {ρ ρ' : ℝ} (h : ρ ≤ ρ') : sitesIn ζ ρ ⊆ sitesIn ζ ρ' :=
  fun _ hj => mem_sitesIn.2 ((mem_sitesIn.1 hj).trans h)

/-- One entry of the list, with the test F in the box of radius ρ₀ about (r,ζ), for an
observation at the time s ≥ r − 512^m ρ₀. There are failure sets Φ J with Φ 0 = F and
the stated chances. On the fields whose largest failed level is J, the weight costs
twice the chance of Φ J times the weight at the allowance enlarged by the loss of
level J, with l for the displacement and for the sites near the box. -/
theorem site_levels (hc : MarkedClocks α μ N M) {om Cr cr : ℝ}
    (hRange : ∀ (a : Time) (ζ : ℤ) (ρ : ℕ), 1 ≤ ρ → ∃ Ψ : ℕ → Set ClockField,
      (∀ e, IsLocal (box a ((2:ℝ)^e * ρ).toNNReal ζ ((2:ℝ)^e * ρ)) (Ψ e)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        (∀ᵐ ω ∂P, (∃ j : ℤ, |j - ζ| ≤ ρ ∧
            2 * (ρ:ℝ) < |rest (N ω) (marks (B ω)) a j - rest (N ω) (marks (B ω)) a ζ|) →
          ∃ e, fieldOf (N ω) (B ω) ∈ Ψ e) ∧
        ∀ e, P.real {ω | fieldOf (N ω) (B ω) ∈ Ψ e} ≤
          Cr * Real.exp (-(cr * ((2:ℝ)^e * ρ)^(1-om))))
    {t r s : Time} (hrt : r ≤ t) (hst : s ≤ t) (y i : ℤ) (h : ℝ) (ζ : ℤ) (hρ : 1 ≤ ρ₀) (m : ℕ)
    (hm : (r:ℝ) - s ≤ lvRad ρ₀ m) {F : Set ClockField}
    (hF : IsLocal (box r ρ₀.toNNReal ζ ρ₀) F) :
    ∃ Φ : ℕ → Set ClockField, Φ 0 = F ∧ (∀ J, MeasurableSet (Φ J)) ∧
      (∀ J, μ {w | clocksOf N M w ∈ Φ (J+1)} ≤
        5 * ((J+2 : ℕ) : ℝ≥0∞) *
            ((sitesIn ζ (lvRad ρ₀ J)).card * ENNReal.ofReal (Real.exp (-lvRad ρ₀ J))) +
          ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
            ENNReal.ofReal (Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide ρ₀ j)^(1-om))))) ∧
      ∀ (J : ℕ) (p : Time), r ≤ p → ∀ G : Set ClockField, MeasurableSet G → ∀ j l : ℕ,
        2 * (lvDepth ρ₀ (max J m) + 1) ≤ l →
        (sitesIn ζ (lvRad ρ₀ J)).card * (2 * (lvDepth ρ₀ (max J m) + 1)) ≤ l →
        ∫⁻ w, (Φ J ∩ {x | ∀ J', J < J' → x ∉ Φ J'}).indicator
            (siteWeight G p s t y i h 0 0 j) (clocksOf N M w) ∂μ ≤
          2 * (μ {w | clocksOf N M w ∈ Φ J} *
            ∫⁻ w, siteWeight G p s t y i (h + lvLoss ρ₀ J) l l j (clocksOf N M w) ∂μ) := by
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
  have hΛ₁ : ∀ J, ∀ i ∈ Sx J, ∀ j : ℤ, |j - i| ≤ 4*(lvDepth ρ₀ J : ℤ) →
      j ∈ sitesIn ζ (lvWide ρ₀ J : ℝ) := by
    intro J i hi j hj
    obtain ⟨h₁,h₂⟩ := abs_le.1 hj
    have h₁' : -(4*(lvDepth ρ₀ J : ℝ)) ≤ (j:ℝ) - i := by exact_mod_cast h₁
    have h₂' : (j:ℝ) - i ≤ 4*(lvDepth ρ₀ J : ℝ) := by exact_mod_cast h₂
    have hi' := abs_le.1 (mem_sitesIn.1 hi)
    have hw := lvWide_ge ρ₀ J
    refine mem_sitesIn.2 (abs_le.2 ⟨?_,?_⟩) <;> linarith [hi'.1, hi'.2]
  -- locality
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
  refine ⟨Φ,rfl,fun J => IsLocal.measurableSet (hΦl J),fun J => ?_,fun J p hrp G hG j l hl hd => ?_⟩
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
      exact ENNReal.ofReal_le_ofReal ((hΨp j Ω μ N M hc).2 e)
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
        (siteWeight G p s t y i h 0 0 j) (clocksOf N M w) ≤
        (Φ J ∩ Q).indicator (siteWeight G p s t y i h 0 0 j) (clocksOf N M w) := by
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
        siteWeight G p s t y i h 0 0 j (clocksOf N M w.1) ≤
          siteWeight G p s t y i (h + lvLoss ρ₀ J) l l j
            (redraw (Sx J : Set ℤ) (lvBot r ρ₀ J) r (clocksOf N M w.1) (clocksOf N M w.2)) := by
      have g₁ : ∀ᵐ w ∂(μ.prod μ), good (N w.1) :=
        Measure.quasiMeasurePreserving_fst.ae ((search_event hc.1).mono fun _ g => g.1)
      have g₂ : ∀ᵐ w ∂(μ.prod μ), (∃ j : ℤ, |j - ζ| ≤ (lvWide ρ₀ J : ℤ) ∧
          2 * (lvWide ρ₀ J : ℝ) < |rest (N w.1) (marks (M w.1)) (lvBot r ρ₀ J) j -
            rest (N w.1) (marks (M w.1)) (lvBot r ρ₀ J) ζ|) →
          ∃ e, fieldOf (N w.1) (M w.1) ∈ Ψ J e :=
        Measure.quasiMeasurePreserving_fst.ae (hΨp J Ω μ N M hc).1
      have g₃ : ∀ᵐ w ∂(μ.prod μ), ∀ q : ℕ, readable (redraw (Sx J : Set ℤ) (lvBot r ρ₀ J) r
          (clocksOf N M w.1) (clocksOf N M w.2)) (lvBot r ρ₀ J) r s t q := by
        rw [ae_all_iff]
        intro q
        have n₀ : μ {w | clocksOf N M w ∈ {x | readable x (lvBot r ρ₀ J) r s t q}ᶜ} = 0 :=
          ae_iff.1 ((regular_ae hc.1).mono fun w hn =>
            field_readable hn (M w) (har J) hrt hst q)
        exact ae_iff.2 ((redraw_prob hc _ (har J)
          (readable_set (lvBot r ρ₀ J) r s t q).compl).trans n₀)
      have g₄ : ∀ᵐ w ∂(μ.prod μ), settled (redraw (Sx J : Set ℤ) (lvBot r ρ₀ J) r
          (clocksOf N M w.1) (clocksOf N M w.2)) s t y (h + lvLoss ρ₀ J) := by
        have n₀ : μ {w | clocksOf N M w ∈ {x | settled x s t y (h + lvLoss ρ₀ J)}ᶜ} = 0 :=
          ae_iff.1 ((search_event hc.1).mono fun w hn =>
            field_settled hn.1 hst (M w) y (h + lvLoss ρ₀ J))
        exact ae_iff.2 ((redraw_prob hc _ (har J)
          (settled_set s t y (h + lvLoss ρ₀ J)).compl).trans n₀)
      filter_upwards [g₁, g₂, g₃, g₄] with w hn hrange hread hset gQ gD
      have px := field_path hn.1 (M w.1)
      have quiet : ∀ j : ℤ, |j - ζ| ≤ (lvWide ρ₀ J : ℤ) →
          |rest (N w.1) (marks (M w.1)) (lvBot r ρ₀ J) j -
            rest (N w.1) (marks (M w.1)) (lvBot r ρ₀ J) ζ| ≤ 2 * (lvWide ρ₀ J : ℝ) := by
        intro j hj
        by_contra gj
        obtain ⟨e,he⟩ := hrange ⟨j,hj,not_le.1 gj⟩
        exact mem_iInter.1 gQ.2 e he
      have calm : Calm (N w.1) (M w.1) (redraw (Sx J : Set ℤ) (lvBot r ρ₀ J) r
          (fieldOf (N w.1) (M w.1)) (clocksOf N M w.2)) (Sx J) (Λ₀ J)
          (sitesIn ζ (lvWide ρ₀ J : ℝ)) (lvDepth ρ₀ J) (A (J+1)) (lvBot r ρ₀ J) r
          (rest (N w.1) (marks (M w.1)) (lvBot r ρ₀ J) ζ - 2 * lvWide ρ₀ J)
          (rest (N w.1) (marks (M w.1)) (lvBot r ρ₀ J) ζ + 2 * lvWide ρ₀ J) := by
        refine ⟨hA J,hΛ₀ J,hΛ₁ J,gQ.1.2.1,fun g => gD (Or.inl g),fun j hj => ?_,fun j hj => ?_⟩
        · have hw := lvWide_ge ρ₀ J
          have hk : (0:ℝ) ≤ lvDepth ρ₀ J := Nat.cast_nonneg _
          have := abs_le.1 (quiet j (abs_int_le ((mem_sitesIn.1 hj).trans (by linarith))))
          linarith [this.1]
        · have := abs_le.1 (quiet j (abs_int_le (mem_sitesIn.1 hj)))
          linarith [this.2]
      have e₁ : h + 2 * max (rest (N w.1) (marks (M w.1)) (lvBot r ρ₀ J) ζ + 2 * lvWide ρ₀ J +
          lvDepth ρ₀ J - (rest (N w.1) (marks (M w.1)) (lvBot r ρ₀ J) ζ - 2 * lvWide ρ₀ J)) 0 =
          h + lvLoss ρ₀ J := by
        have hk : (0:ℝ) ≤ lvDepth ρ₀ J := Nat.cast_nonneg _
        have hW : (0:ℝ) ≤ lvWide ρ₀ J := Nat.cast_nonneg _
        rw [max_eq_left (by linarith)]
        unfold lvLoss
        ring
      refine weight_step (Sx J) (K := lvDepth ρ₀ (max J m) + 1)
        (redraw_later (har J) px _ hrp) ?_ hl hd
      rcases le_total r s with hrs | hsr
      · have key := sites_below hn (har J) hrs hst (clocksOf N M w.2) calm
          (Filter.Eventually.of_forall hread) (by rw [e₁]; exact hset)
        rw [e₁] at key
        exact fun a ha => Or.inl (key ha)
      · have eE : E J = deepSet (Sx J) (lvDepth ρ₀ (max J m) + 1) s r (Λ₀ (max J m))
            (A (max J m + 1)) := by simp only [E, min_eq_left hsr]
        have hA₂ := hAE J
        rw [min_eq_left hsr] at hA₂
        have key := sites_above hn (har J) hsr hrt (clocksOf N M w.2) calm hA₂ (hΛE J)
          (by rw [← eE]; exact gQ.1.2.2) (by rw [← eE]; exact fun g => gD (Or.inr g))
          (Filter.Eventually.of_forall hread) (by rw [e₁]; exact hset)
        rw [e₁] at key
        exact key
    exact (lintegral_mono_ae inc).trans
      (level_weight hc (har J) (siteWeight_meas hG p s t y i h 0 0 j)
        (siteWeight_meas hG p s t y i _ l l j) hQ ((hDm J).union (hEm J)) hΦJ
        (fun x hx => chance_union hx.1.1.1 hx.1.1.2) step)

end Competition

end TetrominoDeposition.Cell
