/-
Le Chen. T:sh-order. One local test: the redraws at the levels above it, the failures
recorded at each level, and the weighted cost of the largest failed level. Book, Chapter 20.
The boxes, the depth test and the recording of failures are those of Cell/RedrawLevels.lean.
The range is that of the square scores, and the event is replaced by the weight.
-/
module

public import TetrominoDeposition.Sh.Redraw.Field
public import TetrominoDeposition.Sh.Redraw.Range
public import TetrominoDeposition.Sh.Contacts.Weighted

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Function Set Filter MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Sh.Redraw

open Graphical Contacts Cell.SpatialTest Cell.Competition Cell.BoxRedraw
open Cell (ClockField Tag fieldOf clocksOf field_paths region)
open Cell.Redraw (prefixAt)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {ρ₀ : ℝ} {r : Time}

/-- The test F reads the box of radius ρ₀ about (r,ζ). There are recorded failures Φ J
in the boxes of radius 512^J ρ₀, with Φ 0 = F and the stated chances. On the fields
whose largest failed level is J the weight with a prefix gate costs twice the chance
of Φ J times the gated weight at the allowance enlarged by the loss of level J. -/
theorem square_levels (hc : MarkedClocks 1 μ N (fun _ => full)) (hp : PathMaxima)
    (hs : ScoreMaxima) {om Cr cr : ℝ}
    (hRange : ∀ (a : Time) (ζ : ℤ) (ρ : ℕ), 1 ≤ ρ → ∃ Ψ : ℕ → Set ClockField,
      (∀ e, IsLocal (box a ((2:ℝ)^e * ρ).toNNReal ζ ((2:ℝ)^e * ρ)) (Ψ e)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        (∀ᵐ ω ∂P, (∃ j : ℤ, |j - ζ| ≤ ρ ∧
            2 * (ρ:ℝ) < |continuation (N ω) a j - continuation (N ω) a ζ|) →
          ∃ e, fieldOf (N ω) full ∈ Ψ e) ∧
        ∀ e, P.real {ω | fieldOf (N ω) full ∈ Ψ e} ≤
          Cr * Real.exp (-(cr * ((2:ℝ)^e * ρ)^(1-om))))
    {s t : Time} (hs0 : 0 < s) (hrs : r ≤ s) (hst : s ≤ t) (ζ : ℤ) (hρ : 1 ≤ ρ₀)
    {F : Set ClockField} (hF : IsLocal (box r ρ₀.toNNReal ζ ρ₀) F) :
    ∃ Φ : ℕ → Set ClockField, Φ 0 = F ∧ (∀ J, MeasurableSet (Φ J)) ∧
      (∀ J, μ {w | fieldOf (N w) full ∈ Φ (J+1)} ≤
        3 * ((sitesIn ζ (lvRad ρ₀ J)).card * ENNReal.ofReal (Real.exp (-lvRad ρ₀ J))) +
          ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
            ENNReal.ofReal (Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide ρ₀ j)^(1-om))))) ∧
      ∀ (J : ℕ) (G : Set ClockField), MeasurableSet G → ∀ (A B : Sources) (a : ℤ) (k : ℕ) (h : ℝ),
        (∫⁻ w in {w | fieldOf (N w) full ∈ Φ J ∩ {x | ∀ J', J < J' → x ∉ Φ J'} ∧
            prefixAt s (fieldOf (N w) full) ∈ G}, Contacts.weight (N w) t A B a h k s ∂μ) ≤
          2 * (μ {w | fieldOf (N w) full ∈ Φ J} *
            ∫⁻ w in {w | prefixAt s (fieldOf (N w) full) ∈ G},
              Contacts.weight (N w) t A B a (h + lvLoss ρ₀ J) k s ∂μ) := by
  classical
  choose Ψ hΨl hΨp using fun J : ℕ => hRange (lvBot r ρ₀ J) ζ (lvWide ρ₀ J) (lvWide_one ρ₀ J)
  let A : ℕ → Tag → Set Time := fun J => box r (lvRad ρ₀ J).toNNReal ζ (lvRad ρ₀ J)
  let Sx : ℕ → Finset ℤ := fun J => sitesIn ζ (lvRad ρ₀ J)
  let Λ₀ : ℕ → Finset ℤ := fun J => sitesIn ζ (lvRad ρ₀ J + 4 * ((lvDepth ρ₀ J + 1 : ℕ) : ℝ))
  let D : ℕ → Set ClockField := fun J =>
    deepSet (Sx J) (lvDepth ρ₀ J + 1) (lvBot r ρ₀ J) r (Λ₀ J) (A (J+1))
  let Rk : ℕ → Set ClockField := fun J =>
    riskSet μ N (fun _ => full) (Sx J : Set ℤ) (lvBot r ρ₀ J) r (Sx (J+1) : Set ℤ)
      (lvBot r ρ₀ (J+1)) r (D J)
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
  refine ⟨Φ,rfl,fun J => IsLocal.measurableSet (hΦl J),fun J => ?_,fun J G hG A' B' a k h => ?_⟩
  · -- the chance of the failures recorded at level J+1
    have hT₀ : 0 < lvRad ρ₀ J := by have := lvRad_one hρ J; linarith
    have hK : 73 * lvRad ρ₀ J ≤ ((lvDepth ρ₀ J + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil (73 * lvRad ρ₀ J)
      push_cast
      unfold lvDepth
      linarith
    have d₁ : μ {w | fieldOf (N w) full ∈ D J} ≤
        (sitesIn ζ (lvRad ρ₀ J)).card * ENNReal.ofReal (Real.exp (-lvRad ρ₀ J)) :=
      deepSet_prob hc (har J) (hA J) (hΛ₀ J) (lvBot_span r hρ J) hT₀ hK
    have d₂ : μ {w | fieldOf (N w) full ∈ Rk J} ≤ 2 * μ {w | fieldOf (N w) full ∈ D J} :=
      risk_prob hc (har J) (har (J+1)) (fun p _ v hv => hv.2.2) (hDs J)
    have d₃ : μ {w | fieldOf (N w) full ∈
        ⋃ j ∈ Finset.range J, ⋃ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), Ψ j e} ≤
        ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
          ENNReal.ofReal (Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide ρ₀ j)^(1-om)))) := by
      have e₁ : {w | fieldOf (N w) full ∈
          ⋃ j ∈ Finset.range J, ⋃ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), Ψ j e} =
          ⋃ j ∈ Finset.range J, ⋃ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
            {w | fieldOf (N w) full ∈ Ψ j e} := by
        ext w
        simp only [mem_ofPred_eq, mem_iUnion]
      rw [e₁]
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun e _ => ?_))
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal ((hΨp j Ω μ N hc.1).2 e)
    rw [hΦs]
    calc μ {w | fieldOf (N w) full ∈ D J ∪ Rk J ∪
          ⋃ j ∈ Finset.range J, ⋃ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), Ψ j e}
        ≤ μ {w | fieldOf (N w) full ∈ D J} + μ {w | fieldOf (N w) full ∈ Rk J} +
          μ {w | fieldOf (N w) full ∈
            ⋃ j ∈ Finset.range J, ⋃ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), Ψ j e} :=
          (measure_union_le ({w | fieldOf (N w) full ∈ D J} ∪ {w | fieldOf (N w) full ∈ Rk J})
            {w | fieldOf (N w) full ∈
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
    let Q : Set ClockField := Φ J ∩
      ({x | redrawChance μ N (fun _ => full) (Sx J : Set ℤ) (lvBot r ρ₀ J) r (D J) x ≤ 1/2} ∩
        (D J)ᶜ ∩ ⋂ e, (Ψ J e)ᶜ)
    have hQ : MeasurableSet Q := (IsLocal.measurableSet (hΦl J)).inter
      (((measurableSet_le (redrawChance_meas hc _ _ _ (hDm J)) measurable_const).inter
        (hDm J).compl).inter (MeasurableSet.iInter fun e => (IsLocal.measurableSet (hΨl J e)).compl))
    have hΦJ : IsLocal (strip (Sx J : Set ℤ) (lvBot r ρ₀ J) r) (Φ J) := by
      rw [← hA_eq]; exact hΦl J
    -- with no failure above J, the requirements of the J-th redraw hold
    have inc : ({w | fieldOf (N w) full ∈ Φ J ∩ {x | ∀ J', J < J' → x ∉ Φ J'} ∧
        prefixAt s (fieldOf (N w) full) ∈ G} : Set Ω) ≤ᵐ[μ]
        {w | fieldOf (N w) full ∈ Q ∧ prefixAt s (fieldOf (N w) full) ∈ G} := by
      filter_upwards [field_paths hc] with w hw g
      obtain ⟨⟨gΦ,gno⟩,gG⟩ := g
      have n₁ : fieldOf (N w) full ∉ Φ (J+1) := gno (J+1) (Nat.lt_succ_self J)
      rw [hΦs] at n₁
      refine ⟨⟨gΦ,⟨?_,fun gD => n₁ (Or.inl (Or.inl gD))⟩,mem_iInter.2 fun e ge =>
        gno (J + (e/9 + 2)) (by omega) (hΨin J e ge)⟩,gG⟩
      by_contra gc
      refine n₁ (Or.inl (Or.inr ?_))
      change (1/2 : ℝ≥0∞) < redrawChance μ N (fun _ => full) (Sx J : Set ℤ) (lvBot r ρ₀ J) r (D J)
        (boxField (lvBot r ρ₀ (J+1)) r
          (region (strip (Sx (J+1) : Set ℤ) (lvBot r ρ₀ (J+1)) r)
            (clocksOf N (fun _ => full) w)))
      rw [redrawChance_inside hc (har J) (har (J+1)) (fun p _ v hv => hv.2.2) (hDs J) hw]
      exact not_le.1 gc
    refine (lintegral_mono_set' inc).trans (weighted_redraw hc hp hs (har J) hrs hs0 hst
      (d := 4 * lvWide ρ₀ J + lvDepth ρ₀ J) le_rfl hQ (fun x hx => hx.1) hΦJ (hDm J) hG
      (fun x hx => hx.2.1.1) ?_ A' B' a k)
    -- on these requirements a shallow redraw moves the free scores by the loss
    filter_upwards [redraw_close hc hp hs (Sx J) (Λ₀ J) (lvDepth ρ₀ J) (A (J+1)) (har J) hrs
      (hA J) (hΛ₀ J), Measure.quasiMeasurePreserving_fst.ae (hΨp J Ω μ N hc.1).1] with w hw hrange
    intro x y hx hy i
    have hk : (0:ℝ) ≤ lvDepth ρ₀ J := Nat.cast_nonneg _
    have hW : (0:ℝ) ≤ lvWide ρ₀ J := Nat.cast_nonneg _
    have quiet : ∀ j : ℤ, |(j:ℝ) - ζ| ≤ (lvWide ρ₀ J : ℝ) →
        |continuation (N w.1) (lvBot r ρ₀ J) j - continuation (N w.1) (lvBot r ρ₀ J) ζ| ≤
          2 * (lvWide ρ₀ J : ℝ) := by
      intro j hj
      by_contra gj
      obtain ⟨e,he⟩ := hrange ⟨j,abs_int_le hj,not_le.1 gj⟩
      exact mem_iInter.1 hx.2.2 e he
    have hw' := lvWide_ge ρ₀ J
    have key := hw hx.2.1.2 hy
      (continuation (N w.1) (lvBot r ρ₀ J) ζ - 2 * lvWide ρ₀ J)
      (continuation (N w.1) (lvBot r ρ₀ J) ζ + 2 * lvWide ρ₀ J) (by linarith only [hW])
      (fun j hj => by
        have := abs_le.1 (quiet j ((mem_sitesIn.1 hj).trans (by linarith only [hw', hk])))
        linarith only [this.1])
      (fun j hj z hz => by
        have hz' : |(z:ℝ) - j| ≤ lvDepth ρ₀ J := by exact_mod_cast hz
        have h1 := abs_sub_le (z:ℝ) j ζ
        have h2 := mem_sitesIn.1 hj
        have := abs_le.1 (quiet z (by linarith only [h1, h2, hz', hw', hk]))
        linarith only [this.2]) i
    exact key.trans (by linarith only)

end TetrominoDeposition.Sh.Redraw
