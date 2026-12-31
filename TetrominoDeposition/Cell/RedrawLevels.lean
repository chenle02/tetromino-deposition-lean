/-
Le Chen. Redraw proof, one entry of the list: the redraws at the levels above it, the failures
recorded at each level, and the cost of the entry. Book, Chapter 15. The range of the flat
height below a box is taken from Cell/RangeCoverTarget.lean.
-/
module

public import TetrominoDeposition.Cell.RedrawLargest
public import TetrominoDeposition.Cell.RangeCoverTarget

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open SpatialTest BoxRedraw IncrementSupply Redraw

open scoped Classical ENNReal

universe u

/-! ### The levels -/

/-- The radius of the J-th redraw: 512^J ρ₀. -/
def lvRad (ρ₀ : ℝ) (J : ℕ) : ℝ := 512^J * ρ₀

/-- The depth allowed in the J-th redraw. -/
def lvDepth (ρ₀ : ℝ) (J : ℕ) : ℕ := ⌈73 * lvRad ρ₀ J⌉₊

/-- The radius on which the range of the heights is asked. -/
def lvWide (ρ₀ : ℝ) (J : ℕ) : ℕ := ⌈lvRad ρ₀ J⌉₊ + 4 * lvDepth ρ₀ J + 1

/-- The bottom time of the J-th box. -/
def lvBot (r : Time) (ρ₀ : ℝ) (J : ℕ) : Time := r - (lvRad ρ₀ J).toNNReal

/-- The loss of allowance in the J-th redraw. -/
def lvLoss (ρ₀ : ℝ) (J : ℕ) : ℝ := 2 * (4 * lvWide ρ₀ J + lvDepth ρ₀ J)

variable {ρ₀ : ℝ} {r : Time}

lemma lvRad_one (hρ : 1 ≤ ρ₀) (J : ℕ) : 1 ≤ lvRad ρ₀ J :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hρ

lemma lvRad_succ (ρ₀ : ℝ) (J : ℕ) : lvRad ρ₀ (J+1) = 512 * lvRad ρ₀ J := by
  unfold lvRad; rw [pow_succ]; ring

lemma lvRad_add (ρ₀ : ℝ) (J n : ℕ) : lvRad ρ₀ (J+n) = 512^n * lvRad ρ₀ J := by
  unfold lvRad; rw [pow_add]; ring

lemma lvDepth_le (hρ : 1 ≤ ρ₀) (J : ℕ) : (lvDepth ρ₀ J : ℝ) ≤ 73 * lvRad ρ₀ J + 1 := by
  have := lvRad_one hρ J
  exact (Nat.ceil_lt_add_one (by linarith)).le

lemma lvWide_le (hρ : 1 ≤ ρ₀) (J : ℕ) : (lvWide ρ₀ J : ℝ) ≤ 299 * lvRad ρ₀ J := by
  have h₁ := lvRad_one hρ J
  have h₂ := lvDepth_le hρ J
  have h₃ := (Nat.ceil_lt_add_one (show 0 ≤ lvRad ρ₀ J by linarith)).le
  unfold lvWide
  push_cast
  linarith

lemma lvWide_ge (ρ₀ : ℝ) (J : ℕ) : lvRad ρ₀ J + 4 * (lvDepth ρ₀ J : ℝ) ≤ lvWide ρ₀ J := by
  have := Nat.le_ceil (lvRad ρ₀ J)
  unfold lvWide
  push_cast
  linarith

lemma lvWide_one (ρ₀ : ℝ) (J : ℕ) : 1 ≤ lvWide ρ₀ J := by unfold lvWide; omega

/-- The box of the depth test lies in the next box. -/
lemma lv_fit (hρ : 1 ≤ ρ₀) (J : ℕ) :
    lvRad ρ₀ J + 4 * ((lvDepth ρ₀ J + 1 : ℕ) : ℝ) ≤ lvRad ρ₀ (J+1) := by
  have h₁ := lvRad_one hρ J
  have h₂ := lvDepth_le hρ J
  rw [lvRad_succ]
  push_cast
  linarith

/-- The box of the e-th range test of level J lies in the box of level
J + e/9 + 2. -/
lemma lv_far (hρ : 1 ≤ ρ₀) (J e : ℕ) :
    lvRad ρ₀ J + (2:ℝ)^e * lvWide ρ₀ J ≤ lvRad ρ₀ (J + (e/9 + 2)) := by
  have h₁ := lvWide_le hρ J
  have h₂ := lvRad_one hρ J
  have h₀ : 0 ≤ lvRad ρ₀ J := by linarith
  have h₃ : (2:ℝ)^(e+9) ≤ 512^(e/9+2) := by
    have e₁ : (512:ℝ)^(e/9+2) = 2^(9*(e/9+2)) := by rw [pow_mul]; norm_num
    rw [e₁]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₄ : (2:ℝ)^(e+9) = 512 * 2^e := by rw [pow_add]; norm_num; ring
  have h₅ : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
  rw [lvRad_add]
  calc lvRad ρ₀ J + (2:ℝ)^e * lvWide ρ₀ J ≤ lvRad ρ₀ J + (2:ℝ)^e * (299 * lvRad ρ₀ J) := by
        gcongr
    _ ≤ (512 * 2^e) * lvRad ρ₀ J := by
        nlinarith [mul_nonneg (sub_nonneg.2 h₅) h₀]
    _ ≤ 512^(e/9+2) * lvRad ρ₀ J := by rw [← h₄]; gcongr

lemma lvBot_le (r : Time) (ρ₀ : ℝ) (J : ℕ) : lvBot r ρ₀ J ≤ r := tsub_le_self

lemma lvBot_anti (r : Time) (hρ : 1 ≤ ρ₀) (J : ℕ) : lvBot r ρ₀ (J+1) ≤ lvBot r ρ₀ J := by
  have := lvRad_one hρ J
  refine tsub_le_tsub_left (Real.toNNReal_le_toNNReal ?_) r
  rw [lvRad_succ]; linarith

lemma lvBot_span (r : Time) (hρ : 1 ≤ ρ₀) (J : ℕ) : (r:ℝ) - lvBot r ρ₀ J ≤ lvRad ρ₀ J := by
  have h₀ : 0 ≤ lvRad ρ₀ J := by have := lvRad_one hρ J; linarith
  have h : (r:ℝ) ≤ (lvBot r ρ₀ J : ℝ) + ((lvRad ρ₀ J).toNNReal : ℝ) := by
    exact_mod_cast (le_tsub_add : r ≤ r - (lvRad ρ₀ J).toNNReal + (lvRad ρ₀ J).toNNReal)
  rw [Real.coe_toNNReal _ h₀] at h
  linarith

lemma box_sub {t₁ t₂ l₁ l₂ : Time} {ζ : ℤ} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (ht : t₁ ≤ t₂)
    (hb : t₂ - l₂ ≤ t₁ - l₁) (p : Tag) : box t₁ l₁ ζ R₁ p ⊆ box t₂ l₂ ζ R₂ p := by
  rintro v ⟨h₁,h₂⟩
  exact ⟨h₁.trans hR,hb.trans_lt h₂.1,h₂.2.trans ht⟩

lemma isLocal_iUnion_prop {A : Tag → Set Time} {p : Prop} {G : p → Set ClockField}
    (h : ∀ hp : p, IsLocal A (G hp)) : IsLocal A (⋃ hp : p, G hp) := by
  by_cases hp : p
  · have e : (⋃ hp : p, G hp) = G hp := by
      ext x
      simp only [mem_iUnion]
      exact ⟨fun ⟨_,g⟩ => g,fun g => ⟨hp,g⟩⟩
    rw [e]; exact h hp
  · have e : (⋃ hp : p, G hp) = ∅ := by
      ext x
      simp only [mem_iUnion, mem_empty_iff_false, iff_false]
      exact fun ⟨g,_⟩ => hp g
    rw [e]; exact isLocal_empty A

lemma abs_int_le {j ζ : ℤ} {W : ℕ} (h : |(j:ℝ) - ζ| ≤ W) : |j - ζ| ≤ (W:ℤ) := by
  have : ((|j - ζ| : ℤ) : ℝ) ≤ ((W:ℤ) : ℝ) := by push_cast; exact h
  exact_mod_cast this

/-! ### One entry -/

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

/-- One entry of the list, with the test F in the box of radius ρ₀ about
(r, ζ). There are failure sets Φ J, J ≥ 0, with Φ 0 = F, each recorded in the
box of radius 512^J ρ₀, with the stated chances, such that if the failures are
summable, then the old event with F costs the sum over J of twice the chance
of Φ J times the chance of the event at the allowance enlarged by the loss
of level J. The event is a prefix gate with a counted contact. -/
theorem entry_levels (hc : MarkedClocks α μ N M) {om Cr cr : ℝ}
    (hRange : ∀ (a : Time) (ζ : ℤ) (ρ : ℕ), 1 ≤ ρ → ∃ Ψ : ℕ → Set ClockField,
      (∀ e, IsLocal (box a ((2:ℝ)^e * ρ).toNNReal ζ ((2:ℝ)^e * ρ)) (Ψ e)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        (∀ᵐ ω ∂P, (∃ j : ℤ, |j - ζ| ≤ ρ ∧
            2 * (ρ:ℝ) < |rest (N ω) (marks (B ω)) a j - rest (N ω) (marks (B ω)) a ζ|) →
          ∃ e, fieldOf (N ω) (B ω) ∈ Ψ e) ∧
        ∀ e, P.real {ω | fieldOf (N ω) (B ω) ∈ Ψ e} ≤
          Cr * Real.exp (-(cr * ((2:ℝ)^e * ρ)^(1-om))))
    {t s : Time} (hrs : r ≤ s) (hst : s ≤ t) (y a i : ℤ) (h : ℝ) (ζ : ℤ) (hρ : 1 ≤ ρ₀)
    {Γ F : Set ClockField} (hΓ : MeasurableSet Γ) (hF : IsLocal (box r ρ₀.toNNReal ζ ρ₀) F) :
    ∃ Φ : ℕ → Set ClockField, Φ 0 = F ∧
      (∀ J, μ {w | clocksOf N M w ∈ Φ (J+1)} ≤
        3 * ((sitesIn ζ (lvRad ρ₀ J)).card * ENNReal.ofReal (Real.exp (-lvRad ρ₀ J))) +
          ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
            ENNReal.ofReal (Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide ρ₀ j)^(1-om))))) ∧
      (∑' J, μ {w | clocksOf N M w ∈ Φ J} ≠ ∞ →
        μ {w | clocksOf N M w ∈ (prefixAt s ⁻¹' Γ ∩ countedField t s y a i h) ∩ F} ≤
          ∑' J, 2 * (μ {w | clocksOf N M w ∈ Φ J} *
            μ {w | clocksOf N M w ∈
              prefixAt s ⁻¹' Γ ∩ countedField t s y a i (h + lvLoss ρ₀ J)})) := by
  choose Ψ hΨl hΨp using fun J : ℕ => hRange (lvBot r ρ₀ J) ζ (lvWide ρ₀ J) (lvWide_one ρ₀ J)
  let A : ℕ → Tag → Set Time := fun J => box r (lvRad ρ₀ J).toNNReal ζ (lvRad ρ₀ J)
  let Sx : ℕ → Finset ℤ := fun J => sitesIn ζ (lvRad ρ₀ J)
  let Λ₀ : ℕ → Finset ℤ := fun J => sitesIn ζ (lvRad ρ₀ J + 4 * ((lvDepth ρ₀ J + 1 : ℕ) : ℝ))
  let D : ℕ → Set ClockField := fun J =>
    deepSet (Sx J) (lvDepth ρ₀ J + 1) (lvBot r ρ₀ J) r (Λ₀ J) (A (J+1))
  let Rk : ℕ → Set ClockField := fun J =>
    riskSet μ N M (Sx J : Set ℤ) (lvBot r ρ₀ J) r (Sx (J+1) : Set ℤ) (lvBot r ρ₀ (J+1)) r (D J)
  let Φ : ℕ → Set ClockField := fun J => Nat.casesOn J F fun J =>
    D J ∪ Rk J ∪ ⋃ j ∈ Finset.range J, ⋃ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), Ψ j e
  have hΦs : ∀ J, Φ (J+1) =
      D J ∪ Rk J ∪ ⋃ j ∈ Finset.range J, ⋃ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), Ψ j e :=
    fun _ => rfl
  have pos : ∀ J, 0 ≤ lvRad ρ₀ J := fun J => by have := lvRad_one hρ J; linarith
  have har : ∀ J, lvBot r ρ₀ J ≤ r := fun J => lvBot_le r ρ₀ J
  have hA_eq : ∀ J, A J = strip (Sx J : Set ℤ) (lvBot r ρ₀ J) r := fun J => box_strip _ _ _ _
  -- the box of the depth test
  have hA : ∀ J, ∀ p : Tag, p.1 ∈ Λ₀ J → Ioc (lvBot r ρ₀ J) r ⊆ A (J+1) p := by
    intro J p hp v hv
    exact ⟨(mem_sitesIn.1 hp).trans (lv_fit hρ J),(lvBot_anti r hρ J).trans_lt hv.1,hv.2⟩
  have hΛ₀ : ∀ J, ∀ i ∈ Sx J, Finset.Icc (i - 4*((lvDepth ρ₀ J + 1 : ℕ) : ℤ))
      (i + 4*((lvDepth ρ₀ J + 1 : ℕ) : ℤ)) ⊆ Λ₀ J := by
    intro J i hi j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.1 hj
    have h₁' : (i:ℝ) - 4*((lvDepth ρ₀ J + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast h₁
    have h₂' : (j:ℝ) ≤ i + 4*((lvDepth ρ₀ J + 1 : ℕ) : ℝ) := by exact_mod_cast h₂
    have hi' := abs_le.1 (mem_sitesIn.1 hi)
    refine mem_sitesIn.2 (abs_le.2 ⟨?_,?_⟩) <;> linarith [hi'.1, hi'.2]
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
  have hDm : ∀ J, MeasurableSet (D J) := fun J => IsLocal.measurableSet (hDl J)
  have hDs : ∀ J, IsLocal (strip (Sx (J+1) : Set ℤ) (lvBot r ρ₀ (J+1)) r) (D J) := fun J => by
    rw [← hA_eq]; exact hDl J
  have hRl : ∀ J, IsLocal (A (J+1)) (Rk J) := fun J => by
    rw [hA_eq]; exact riskSet_local hc _ _ _ _ _ _ (hDm J)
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
    exact Or.inr (mem_biUnion (Finset.mem_range.2 (by omega))
      (mem_biUnion (Finset.mem_Ico.2 ⟨by omega,by omega⟩) hx))
  have hΦl : ∀ J, IsLocal (A J) (Φ J) := by
    intro J
    cases J with
    | zero =>
      have e₀ : lvRad ρ₀ 0 = ρ₀ := by simp [lvRad]
      change IsLocal (box r (lvRad ρ₀ 0).toNNReal ζ (lvRad ρ₀ 0)) F
      rw [e₀]; exact hF
    | succ J =>
      rw [hΦs]
      refine ((hDl J).union (hRl J)).union (IsLocal.iUnion fun j => isLocal_iUnion_prop fun hj =>
        IsLocal.iUnion fun e => isLocal_iUnion_prop fun he => ?_)
      have e₁ : j + (e/9 + 2) = J + 1 := by
        have := Finset.mem_range.1 hj
        have := Finset.mem_Ico.1 he
        omega
      rw [← e₁]; exact hΨA j e
  refine ⟨Φ,rfl,fun J => ?_,fun hs => ?_⟩
  · -- the chance of the failures recorded at level J+1
    have hT₀ : 0 < lvRad ρ₀ J := by have := lvRad_one hρ J; linarith
    have hK : 73 * lvRad ρ₀ J ≤ ((lvDepth ρ₀ J + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil (73 * lvRad ρ₀ J)
      push_cast
      unfold lvDepth
      linarith
    have d₁ : μ {w | clocksOf N M w ∈ D J} ≤
        (sitesIn ζ (lvRad ρ₀ J)).card * ENNReal.ofReal (Real.exp (-lvRad ρ₀ J)) :=
      deepSet_prob hc (har J) (hA J) (hΛ₀ J) (lvBot_span r hρ J) hT₀ hK
    have d₂ : μ {w | clocksOf N M w ∈ Rk J} ≤ 2 * μ {w | clocksOf N M w ∈ D J} :=
      risk_prob hc (har J) (har (J+1)) (fun p _ v hv => hv.2.2) (hDs J)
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
    rw [hΦs]
    calc μ {w | clocksOf N M w ∈ D J ∪ Rk J ∪
          ⋃ j ∈ Finset.range J, ⋃ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), Ψ j e}
        ≤ μ {w | clocksOf N M w ∈ D J} + μ {w | clocksOf N M w ∈ Rk J} +
          μ {w | clocksOf N M w ∈
            ⋃ j ∈ Finset.range J, ⋃ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), Ψ j e} :=
          (measure_union_le ({w | clocksOf N M w ∈ D J} ∪ {w | clocksOf N M w ∈ Rk J})
            {w | clocksOf N M w ∈
              ⋃ j ∈ Finset.range J, ⋃ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), Ψ j e}).trans
            (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ 3 * ((sitesIn ζ (lvRad ρ₀ J)).card * ENNReal.ofReal (Real.exp (-lvRad ρ₀ J))) +
          ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
            ENNReal.ofReal (Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide ρ₀ j)^(1-om)))) := by
          have d₂' := d₂.trans (mul_le_mul_right d₁ 2)
          have three : (3:ℝ≥0∞) = 1 + 2 := by norm_num
          rw [three, add_mul, one_mul]
          exact add_le_add (add_le_add d₁ d₂') d₃
  · -- the largest failed level
    have L := largest_failure μ (fun J => {w | clocksOf N M w ∈ Φ J})
      {w | clocksOf N M w ∈ prefixAt s ⁻¹' Γ ∩ countedField t s y a i h} hs
    refine L.trans (tsum_le_tsum fun J => ?_)
    let Q : Set ClockField := {x | redrawChance μ N M (Sx J : Set ℤ) (lvBot r ρ₀ J) r (D J) x ≤ 1/2} ∩
      (D J)ᶜ ∩ ⋂ e, (Ψ J e)ᶜ
    have hQ : MeasurableSet Q :=
      ((measurableSet_le (redrawChance_meas hc _ _ _ (hDm J)) measurable_const).inter
        (hDm J).compl).inter (MeasurableSet.iInter fun e => (IsLocal.measurableSet (hΨl J e)).compl)
    have hPre : MeasurableSet (prefixAt s ⁻¹' Γ) := restart_meas (fun _ => s) hΓ
    have hE : ∀ h' : ℝ, MeasurableSet (prefixAt s ⁻¹' Γ ∩ countedField t s y a i h') :=
      fun h' => hPre.inter (countedField_meas t s y a i h')
    have hΦJ : IsLocal (strip (Sx J : Set ℤ) (lvBot r ρ₀ J) r) (Φ J) := by
      rw [← hA_eq]; exact hΦl J
    -- with no failure above J, the requirements of the J-th redraw hold
    have inc : ({w | clocksOf N M w ∈ prefixAt s ⁻¹' Γ ∩ countedField t s y a i h} ∩
        {w | clocksOf N M w ∈ Φ J} ∩ {w | ∀ J', J < J' → w ∉ {w | clocksOf N M w ∈ Φ J'}} :
          Set Ω) ≤ᵐ[μ]
        {w | clocksOf N M w ∈ (prefixAt s ⁻¹' Γ ∩ countedField t s y a i h) ∩ Φ J ∩ Q} := by
      filter_upwards [field_paths hc] with w hw g
      obtain ⟨⟨gE,gΦ⟩,gno⟩ := g
      have n₁ : clocksOf N M w ∉ Φ (J+1) := gno (J+1) (Nat.lt_succ_self J)
      rw [hΦs] at n₁
      refine ⟨⟨gE,gΦ⟩,⟨?_,fun gD => n₁ (Or.inl (Or.inl gD))⟩,mem_iInter.2 fun e ge =>
        gno (J + (e/9 + 2)) (by omega) (hΨin J e ge)⟩
      by_contra gc
      refine n₁ (Or.inl (Or.inr ?_))
      change (1/2 : ℝ≥0∞) < redrawChance μ N M (Sx J : Set ℤ) (lvBot r ρ₀ J) r (D J)
        (boxField (lvBot r ρ₀ (J+1)) r
          (region (strip (Sx (J+1) : Set ℤ) (lvBot r ρ₀ (J+1)) r) (clocksOf N M w)))
      rw [redrawChance_inside hc (har J) (har (J+1)) (fun p _ v hv => hv.2.2) (hDs J) hw]
      exact not_le.1 gc
    -- on these requirements a shallow redraw keeps the event
    have step : ∀ᵐ w ∂(μ.prod μ),
        clocksOf N M w.1 ∈ prefixAt s ⁻¹' Γ ∩ countedField t s y a i h →
        clocksOf N M w.1 ∈ Q →
        redraw (Sx J : Set ℤ) (lvBot r ρ₀ J) r (clocksOf N M w.1) (clocksOf N M w.2) ∉ D J →
        redraw (Sx J : Set ℤ) (lvBot r ρ₀ J) r (clocksOf N M w.1) (clocksOf N M w.2) ∈
          prefixAt s ⁻¹' Γ ∩ countedField t s y a i (h + lvLoss ρ₀ J) := by
      have g₁ : ∀ᵐ w ∂(μ.prod μ), good (N w.1) :=
        Measure.quasiMeasurePreserving_fst.ae ((search_event hc.1).mono fun _ g => g.1)
      have g₂ : ∀ᵐ w ∂(μ.prod μ), (∃ j : ℤ, |j - ζ| ≤ (lvWide ρ₀ J : ℤ) ∧
          2 * (lvWide ρ₀ J : ℝ) < |rest (N w.1) (marks (M w.1)) (lvBot r ρ₀ J) j -
            rest (N w.1) (marks (M w.1)) (lvBot r ρ₀ J) ζ|) →
          ∃ e, fieldOf (N w.1) (M w.1) ∈ Ψ J e :=
        Measure.quasiMeasurePreserving_fst.ae (hΨp J Ω μ N M hc).1
      have g₃ : ∀ᵐ w ∂(μ.prod μ), ∀ q : ℕ, nice (redraw (Sx J : Set ℤ) (lvBot r ρ₀ J) r
          (clocksOf N M w.1) (clocksOf N M w.2)) (lvBot r ρ₀ J) r s t q := by
        rw [ae_all_iff]
        intro q
        have n₀ : μ {w | clocksOf N M w ∈ {x | nice x (lvBot r ρ₀ J) r s t q}ᶜ} = 0 :=
          ae_iff.1 ((regular_ae hc.1).mono fun w hn =>
            field_nice hn (M w) (har J) hrs hst q)
        exact ae_iff.2 ((redraw_prob hc _ (har J)
          (nice_set (lvBot r ρ₀ J) r s t q).compl).trans n₀)
      filter_upwards [g₁, g₂, g₃] with w hn hrange hnice gE gQ gD
      have px := field_path hn.1 (M w.1)
      refine ⟨?_,?_⟩
      · change restart (fun _ => s) (redraw (Sx J : Set ℤ) (lvBot r ρ₀ J) r
          (clocksOf N M w.1) (clocksOf N M w.2)) ∈ Γ
        rw [show clocksOf N M w.1 = fieldOf (N w.1) (M w.1) from rfl,
          redraw_later (har J) px _ hrs]
        exact gE.1
      · have quiet : ∀ j : ℤ, |j - ζ| ≤ (lvWide ρ₀ J : ℤ) →
            |rest (N w.1) (marks (M w.1)) (lvBot r ρ₀ J) j -
              rest (N w.1) (marks (M w.1)) (lvBot r ρ₀ J) ζ| ≤ 2 * (lvWide ρ₀ J : ℝ) := by
          intro j hj
          by_contra gj
          obtain ⟨e,he⟩ := hrange ⟨j,hj,not_le.1 gj⟩
          exact mem_iInter.1 gQ.2 e he
        have lo : ∀ j ∈ Sx J, rest (N w.1) (marks (M w.1)) (lvBot r ρ₀ J) ζ - 2 * lvWide ρ₀ J ≤
            rest (N w.1) (marks (M w.1)) (lvBot r ρ₀ J) j := by
          intro j hj
          have hw := lvWide_ge ρ₀ J
          have hk : (0:ℝ) ≤ lvDepth ρ₀ J := Nat.cast_nonneg _
          have := abs_le.1 (quiet j (abs_int_le ((mem_sitesIn.1 hj).trans (by linarith))))
          linarith [this.1]
        have up : ∀ j ∈ sitesIn ζ (lvWide ρ₀ J : ℝ),
            rest (N w.1) (marks (M w.1)) (lvBot r ρ₀ J) j ≤
              rest (N w.1) (marks (M w.1)) (lvBot r ρ₀ J) ζ + 2 * lvWide ρ₀ J := by
          intro j hj
          have := abs_le.1 (quiet j (abs_int_le (mem_sitesIn.1 hj)))
          linarith [this.2]
        have key := replay_redraw (B := M w.1) hn (Sx J) (Λ₀ J) (sitesIn ζ (lvWide ρ₀ J : ℝ))
          (lvDepth ρ₀ J) (A (J+1)) (har J) hrs hst y a i h (hA J) (hΛ₀ J) (hΛ₁ J)
          (clocksOf N M w.2) (Filter.Eventually.of_forall hnice) gQ.1.2 gD lo up gE.2
        have e₁ : h + 2 * max (rest (N w.1) (marks (M w.1)) (lvBot r ρ₀ J) ζ + 2 * lvWide ρ₀ J +
            lvDepth ρ₀ J - (rest (N w.1) (marks (M w.1)) (lvBot r ρ₀ J) ζ - 2 * lvWide ρ₀ J)) 0 =
            h + lvLoss ρ₀ J := by
          have hk : (0:ℝ) ≤ lvDepth ρ₀ J := Nat.cast_nonneg _
          have hW : (0:ℝ) ≤ lvWide ρ₀ J := Nat.cast_nonneg _
          rw [max_eq_left (by linarith)]
          unfold lvLoss
          ring
        rw [e₁] at key
        exact key
    exact (measure_mono_ae inc).trans
      (level_bound hc (har J) (hE h) hQ (hDm J) (hE _) hΦJ (fun x hx => hx.1.1) step)

end Competition

end TetrominoDeposition.Cell
