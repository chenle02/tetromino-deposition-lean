/-
Le Chen. Redraw proof, one level of the probability step: the chance that the redrawn field is
deep, as a local test of the old field, and the product bound for one redraw. Book, Chapter 15
(the chance at most 1/2).
-/
module

public import TetrominoDeposition.Cell.ReplayRedraw
public import TetrominoDeposition.Cell.LocalTests

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open SpatialTest BoxRedraw

open scoped Classical ENNReal

variable {S S' : Set ℤ} {a r b₀ t : Time} {A : Tag → Set Time} {x x₁ x₂ y : ClockField}

/-! ### The redraw read in a larger region -/

lemma region_of {p : Tag} {u v : Time} (c : u ≤ v ∧ Ioc u v ⊆ A p) (z : ClockField) :
    region A z (p,u,v) = z p v - z p u := by
  simp only [region, c, and_self, ite_true]

lemma region_not {p : Tag} {u v : Time} (c : ¬ (u ≤ v ∧ Ioc u v ⊆ A p)) (z : ClockField) :
    region A z (p,u,v) = 0 := by
  simp only [region, c, ite_false]

lemma region_inc (e : region A x₁ = region A x₂) {p : Tag} {u v : Time}
    (c : u ≤ v ∧ Ioc u v ⊆ A p) : x₁ p v - x₁ p u = x₂ p v - x₂ p u := by
  have h := congrFun e (p,u,v)
  rwa [region_of c, region_of c] at h

/-- The redraw of the box S × (a,r], read in a region that ends at time r on
the sites of S, depends on the old field only through that region. -/
theorem region_redraw (har : a ≤ r) (hA : ∀ p : Tag, p.1 ∈ S → A p ⊆ Iic r)
    (h₁ : ∀ p, x₁ p 0 = 0 ∧ Monotone (x₁ p)) (h₂ : ∀ p, x₂ p 0 = 0 ∧ Monotone (x₂ p))
    (hy : ∀ p, Monotone (y p)) (e : region A x₁ = region A x₂) :
    region A (redraw S a r x₁ y) = region A (redraw S a r x₂ y) := by
  funext o
  obtain ⟨p,u,v⟩ := o
  by_cases c : u ≤ v ∧ Ioc u v ⊆ A p
  · rw [region_of c, region_of c]
    by_cases hp : p.1 ∈ S
    · rcases c.1.eq_or_lt with huv | huv
      · subst huv; simp
      · have hvr : v ≤ r := hA p hp (c.2 ⟨huv,le_rfl⟩)
        have hur : u ≤ r := huv.le.trans hvr
        have sub : Ioc (min u a) (min v a) ⊆ A p := by
          intro w hw
          refine c.2 ⟨?_,hw.2.trans (min_le_left _ _)⟩
          rcases le_total u a with g | g
          · rw [min_eq_left g] at hw; exact hw.1
          · rw [min_eq_right g] at hw
            exact absurd (hw.2.trans (min_le_right _ _)) (not_le.2 hw.1)
        have i := region_inc e ⟨min_le_min_right a c.1,sub⟩
        rw [redraw_on har (h₁ p).1 hp, redraw_on har (h₁ p).1 hp, redraw_on har (h₂ p).1 hp,
          redraw_on har (h₂ p).1 hp, min_eq_left hvr, min_eq_left hur, max_eq_right hvr,
          max_eq_right hur]
        have m₁ := (h₁ p).2 (min_le_min_right a c.1)
        have m₂ := (h₂ p).2 (min_le_min_right a c.1)
        have m₃ := hy p (max_le_max_left a c.1)
        omega
    · rw [redraw_off (h₁ p).1 hp, redraw_off (h₁ p).1 hp, redraw_off (h₂ p).1 hp,
        redraw_off (h₂ p).1 hp]
      exact region_inc e c
  · rw [region_not c, region_not c]

/-- The field of the launches recorded in a box with times (b₀,t]. -/
def boxField (b₀ t : Time) (o : Observation → ℕ) : ClockField :=
  fun p τ => o (p,b₀,max b₀ (min τ t))

lemma boxField_meas (b₀ t : Time) : Measurable (boxField b₀ t) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

lemma boxField_apply (hbt : b₀ ≤ t) (x : ClockField) (p : Tag) (τ : Time) :
    boxField b₀ t (region (strip S' b₀ t) x) p τ =
      if p.1 ∈ S' then x p (max b₀ (min τ t)) - x p b₀ else 0 := by
  by_cases hp : p.1 ∈ S'
  · simp only [hp, ↓reduceIte]
    exact region_strip hp x le_rfl (le_max_left _ _) (max_le hbt (min_le_right _ _))
  · simp only [hp, ↓reduceIte]
    by_cases c : b₀ ≤ max b₀ (min τ t) ∧ Ioc b₀ (max b₀ (min τ t)) ⊆ strip S' b₀ t p
    · have g : max b₀ (min τ t) ≤ b₀ := by
        by_contra g
        exact hp (c.2 ⟨not_le.1 g,le_rfl⟩).1
      change region (strip S' b₀ t) x (p,b₀,max b₀ (min τ t)) = 0
      rw [region_of c, le_antisymm g (le_max_left _ _), Nat.sub_self]
    · exact region_not c x

lemma boxField_path (hbt : b₀ ≤ t) (hx : ∀ p, Monotone (x p)) (p : Tag) :
    boxField b₀ t (region (strip S' b₀ t) x) p 0 = 0 ∧
      Monotone (boxField b₀ t (region (strip S' b₀ t) x) p) := by
  constructor
  · rw [boxField_apply hbt]
    split_ifs
    · simp
    · rfl
  · intro τ τ' h
    rw [boxField_apply hbt, boxField_apply hbt]
    split_ifs
    · exact Nat.sub_le_sub_right (hx p (max_le_max_left _ (min_le_min_right _ h))) _
    · exact le_rfl

lemma boxField_region (hbt : b₀ ≤ t) (hx : ∀ p, Monotone (x p)) :
    region (strip S' b₀ t) (boxField b₀ t (region (strip S' b₀ t) x)) =
      region (strip S' b₀ t) x := by
  funext o
  obtain ⟨p,u,v⟩ := o
  by_cases c : u ≤ v ∧ Ioc u v ⊆ strip S' b₀ t p
  · rw [region_of c, region_of c, boxField_apply hbt, boxField_apply hbt]
    rcases c.1.eq_or_lt with h | h
    · subst h; simp
    · have hv := c.2 ⟨h,le_rfl⟩
      have hu : b₀ ≤ u := by
        by_contra g
        have hw := c.2 (show min v b₀ ∈ Ioc u v from ⟨lt_min h (not_le.1 g),min_le_left _ _⟩)
        exact absurd (min_le_right v b₀) (not_le.2 hw.2.1)
      simp only [hv.1, ↓reduceIte]
      rw [min_eq_left hv.2.2, max_eq_right hv.2.1.le,
        min_eq_left (h.le.trans hv.2.2), max_eq_right hu]
      have := hx p hu
      have := hx p h.le
      omega
  · rw [region_not c, region_not c]

/-! ### The chance that the redrawn field fails a test -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {D : Set ClockField}

/-- The chance over the new clocks that the redraw of x lies in D. -/
def redrawChance (μ : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (S : Set ℤ) (a r : Time)
    (D : Set ClockField) (x : ClockField) : ℝ≥0∞ :=
  μ {w | redraw S a r x (clocksOf N M w) ∈ D}

omit [IsProbabilityMeasure μ] in
lemma redraw_pair_meas (h : MarkedClocks α μ N M) (S : Set ℤ) (a r : Time) :
    Measurable fun z : ClockField × Ω => redraw S a r z.1 (clocksOf N M z.2) :=
  (redraw_meas S a r).comp (measurable_fst.prodMk ((clocks_meas h).comp measurable_snd))

lemma redrawChance_meas (h : MarkedClocks α μ N M) (S : Set ℤ) (a r : Time) (hD : MeasurableSet D) :
    Measurable (redrawChance μ N M S a r D) :=
  measurable_measure_prodMk_left (redraw_pair_meas h S a r hD)

/-- The test of the old field: read in the box S' × (b₀,t], the chance is
more than one half. -/
def riskSet (μ : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (S : Set ℤ) (a r : Time)
    (S' : Set ℤ) (b₀ t : Time) (D : Set ClockField) : Set ClockField :=
  {x | (1/2 : ℝ≥0∞) < redrawChance μ N M S a r D (boxField b₀ t (region (strip S' b₀ t) x))}

lemma riskSet_local (h : MarkedClocks α μ N M) (S : Set ℤ) (a r : Time) (S' : Set ℤ)
    (b₀ t : Time) (hD : MeasurableSet D) :
    IsLocal (strip S' b₀ t) (riskSet μ N M S a r S' b₀ t D) :=
  ⟨{o | (1/2 : ℝ≥0∞) < redrawChance μ N M S a r D (boxField b₀ t o)},
    measurableSet_lt measurable_const ((redrawChance_meas h S a r hD).comp (boxField_meas b₀ t)),rfl⟩

/-- On good paths the chance is the same when the old field is read in the box. -/
lemma redrawChance_inside (h : MarkedClocks α μ N M) (har : a ≤ r) (hbt : b₀ ≤ t)
    (hA : ∀ p : Tag, p.1 ∈ S → strip S' b₀ t p ⊆ Iic r) (hD : IsLocal (strip S' b₀ t) D)
    (hx : ∀ p, x p 0 = 0 ∧ Monotone (x p)) :
    redrawChance μ N M S a r D (boxField b₀ t (region (strip S' b₀ t) x)) = redrawChance μ N M S a r D x := by
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [field_paths h] with w hw
  exact IsLocal.agree hD (region_redraw har hA (boxField_path hbt fun p => (hx p).2) hx
    (fun p => (hw p).2) (boxField_region hbt fun p => (hx p).2))

/-- The redraw of the field by an independent copy, on the product space. -/
lemma redraw_prob (h : MarkedClocks α μ N M) (S : Set ℤ) (har : a ≤ r) (hD : MeasurableSet D) :
    (μ.prod μ) {w | redraw S a r (clocksOf N M w.1) (clocksOf N M w.2) ∈ D} =
      μ {w | clocksOf N M w ∈ D} := by
  have m := clocks_meas h
  have mR : Measurable fun w : Ω × Ω => redraw S a r (clocksOf N M w.1) (clocksOf N M w.2) :=
    (redraw_meas S a r).comp ((m.comp measurable_fst).prodMk (m.comp measurable_snd))
  have e := congrArg (fun ν : Measure ClockField => ν D) (redraw_law h S har)
  simp only [Measure.map_apply mR hD, Measure.map_apply m hD] at e
  exact e

/-- Markov: the test fails with at most twice the chance of D. -/
lemma risk_prob (h : MarkedClocks α μ N M) (har : a ≤ r) (hbt : b₀ ≤ t)
    (hA : ∀ p : Tag, p.1 ∈ S → strip S' b₀ t p ⊆ Iic r) (hD : IsLocal (strip S' b₀ t) D) :
    μ {w | clocksOf N M w ∈ riskSet μ N M S a r S' b₀ t D} ≤ 2 * μ {w | clocksOf N M w ∈ D} := by
  have m := clocks_meas h
  have hD' := IsLocal.measurableSet hD
  have mc := (redrawChance_meas h S a r hD').comp m
  have sub : {w | clocksOf N M w ∈ riskSet μ N M S a r S' b₀ t D} ≤ᵐ[μ]
      {w | (1/2 : ℝ≥0∞) ≤ redrawChance μ N M S a r D (clocksOf N M w)} := by
    filter_upwards [field_paths h] with w hw g
    have g' : (1/2 : ℝ≥0∞) < redrawChance μ N M S a r D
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

/-! ### One redraw -/

/-- One level of the redraw. E is the old event, Φ the failure recorded at this
box, Q the requirements of the redraw, among them that the chance of D after
the redraw is at most one half; if on E and Q a redraw outside D lies in E',
then E, Φ and Q together cost twice the product of the failure and E'. -/
theorem level_bound (h : MarkedClocks α μ N M) (har : a ≤ r) {E E' Φ Q : Set ClockField}
    (hE : MeasurableSet E) (hQ : MeasurableSet Q) (hD : MeasurableSet D) (hE' : MeasurableSet E')
    (hΦ : IsLocal (strip S a r) Φ) (half : ∀ x ∈ Q, redrawChance μ N M S a r D x ≤ 1/2)
    (step : ∀ᵐ w ∂(μ.prod μ), clocksOf N M w.1 ∈ E → clocksOf N M w.1 ∈ Q →
      redraw S a r (clocksOf N M w.1) (clocksOf N M w.2) ∉ D →
      redraw S a r (clocksOf N M w.1) (clocksOf N M w.2) ∈ E') :
    μ {w | clocksOf N M w ∈ E ∩ Φ ∩ Q} ≤
      2 * (μ {w | clocksOf N M w ∈ Φ} * μ {w | clocksOf N M w ∈ E'}) := by
  have m := clocks_meas h
  have hΦ' := IsLocal.measurableSet hΦ
  have hG : MeasurableSet (E ∩ Φ ∩ Q) := (hE.inter hΦ').inter hQ
  let R : Ω × Ω → ClockField := fun w => redraw S a r (clocksOf N M w.1) (clocksOf N M w.2)
  have mR : Measurable R :=
    (redraw_meas S a r).comp ((m.comp measurable_fst).prodMk (m.comp measurable_snd))
  let T : Set (Ω × Ω) := {w | clocksOf N M w.1 ∈ E ∩ Φ ∩ Q ∧ R w ∈ Dᶜ}
  have hT : MeasurableSet T := ((m.comp measurable_fst) hG).inter (mR hD.compl)
  -- the redraw succeeds with chance at least one half
  have c₁ : (1/2 : ℝ≥0∞) * μ {w | clocksOf N M w ∈ E ∩ Φ ∩ Q} ≤ (μ.prod μ) T := by
    refine ((lintegral_indicator_const (m hG) (1/2 : ℝ≥0∞)).symm.trans_le
      (lintegral_mono fun w => ?_)).trans_eq (Measure.prod_apply hT).symm
    by_cases hw : clocksOf N M w ∈ E ∩ Φ ∩ Q
    · have sec : Prod.mk w ⁻¹' T = {w' | redraw S a r (clocksOf N M w) (clocksOf N M w') ∈ D}ᶜ := by
        ext w'
        simp only [T, R, mem_preimage, mem_ofPred_eq, hw, true_and, mem_compl_iff]
      have ms : MeasurableSet {w' | redraw S a r (clocksOf N M w) (clocksOf N M w') ∈ D} :=
        ((redraw_pair_meas h S a r).comp (measurable_const.prodMk measurable_id)) hD
      have hc := half _ hw.2
      rw [indicator_of_mem (show w ∈ clocksOf N M ⁻¹' (E ∩ Φ ∩ Q) from hw), sec,
        measure_compl ms (measure_ne_top _ _), measure_univ,
        ← ENNReal.sub_half ENNReal.one_ne_top]
      exact tsub_le_tsub_left hc 1
    · rw [indicator_of_notMem (show w ∉ clocksOf N M ⁻¹' (E ∩ Φ ∩ Q) from hw)]
      exact zero_le
  -- on success the new field has the event
  have c₂ : (μ.prod μ) T ≤ (μ.prod μ) {w | clocksOf N M w.1 ∈ Φ ∧ R w ∈ E'} := by
    refine measure_mono_ae ?_
    filter_upwards [step] with w hw g
    exact ⟨g.1.1.2,hw g.1.1.1 g.1.2 g.2⟩
  -- the failure reads only the old box
  have c₃ : (μ.prod μ) {w | clocksOf N M w.1 ∈ Φ ∧ R w ∈ E'} =
      μ {w | clocksOf N M w ∈ Φ} * μ {w | clocksOf N M w ∈ E'} := by
    obtain ⟨D₀,hD₀,rfl⟩ := hΦ
    have ind := (redraw_indep h S a r).measure_inter_preimage_eq_mul _ _ hD₀ hE'
    have e₁ : (μ.prod μ) ((fun w : Ω × Ω => region (strip S a r) (clocksOf N M w.1)) ⁻¹' D₀) =
        μ {w | clocksOf N M w ∈ region (strip S a r) ⁻¹' D₀} := by
      have : (fun w : Ω × Ω => region (strip S a r) (clocksOf N M w.1)) ⁻¹' D₀ =
          {w | clocksOf N M w ∈ region (strip S a r) ⁻¹' D₀} ×ˢ (univ : Set Ω) := by
        ext w; simp
      rw [this, Measure.prod_prod, measure_univ, mul_one]
    rw [← e₁, ← redraw_prob h S har hE']
    exact ind
  have two : (2:ℝ≥0∞) * (1/2) = 1 := by
    rw [one_div]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc μ {w | clocksOf N M w ∈ E ∩ Φ ∩ Q}
      = 2 * ((1/2) * μ {w | clocksOf N M w ∈ E ∩ Φ ∩ Q}) := by rw [← mul_assoc, two, one_mul]
    _ ≤ 2 * (μ.prod μ) T := by gcongr
    _ ≤ 2 * (μ.prod μ) {w | clocksOf N M w.1 ∈ Φ ∧ R w ∈ E'} := by gcongr
    _ = 2 * (μ {w | clocksOf N M w ∈ Φ} * μ {w | clocksOf N M w ∈ E'}) := by rw [c₃]

end Competition

end TetrominoDeposition.Cell
