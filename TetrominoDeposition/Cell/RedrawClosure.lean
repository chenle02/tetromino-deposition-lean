/-
Le Chen. Redraw proof, the closure: the cost of one entry in closed form, the sum over the
entries of the list, and RedrawCost from the range cover. Book, Chapter 15 (L:fixed-redraw).
-/
module

public import TetrominoDeposition.Cell.RedrawNumbers

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open SpatialTest BoxRedraw IncrementSupply Redraw

open scoped Classical ENNReal

universe u

/-- The entries with an open gate up to a level, counted by the clause of the
list. -/
lemma encard_levels {K : ℝ} {lev : ℕ → ℕ} {G : ℕ → Set ClockField} {x : ClockField}
    (hcount : ∀ j : ℕ, {k | lev k = j ∧ x ∈ G k}.encard ≤ ((⌈K * (1 + (2:ℝ)^j)^K⌉₊ : ℕ) : ℕ∞))
    (lam : ℕ) : {k | lev k ≤ lam ∧ x ∈ G k}.encard ≤ ((lvCount K lam : ℕ) : ℕ∞) := by
  induction lam with
  | zero =>
    have e : {k | lev k ≤ 0 ∧ x ∈ G k} = {k | lev k = 0 ∧ x ∈ G k} := by
      ext k; simp only [mem_ofPred_eq, Nat.le_zero]
    rw [e]
    simpa [lvCount] using hcount 0
  | succ lam ih =>
    have e : {k | lev k ≤ lam + 1 ∧ x ∈ G k} =
        {k | lev k ≤ lam ∧ x ∈ G k} ∪ {k | lev k = lam + 1 ∧ x ∈ G k} := by
      ext k
      simp only [mem_ofPred_eq, mem_union]
      constructor
      · rintro ⟨h₁,h₂⟩
        rcases Nat.lt_or_ge lam (lev k) with g | g
        · exact Or.inr ⟨by omega,h₂⟩
        · exact Or.inl ⟨g,h₂⟩
      · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
        · exact ⟨by omega,h₂⟩
        · exact ⟨by omega,h₂⟩
    have e₂ : lvCount K (lam+1) = lvCount K lam + ⌈K * (1 + (2:ℝ)^(lam+1))^K⌉₊ := by
      unfold lvCount; rw [Finset.sum_range_succ]
    rw [e, e₂, Nat.cast_add]
    exact (Set.encard_union_le _ _).trans (add_le_add ih (hcount (lam+1)))

/-- The chances of a level as one real number. -/
lemma ofReal_level (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (J : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ j e, 0 ≤ f j e) :
    3 * ((n:ℝ≥0∞) * ENNReal.ofReal x) +
        ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), ENNReal.ofReal (f j e) =
      ENNReal.ofReal (3 * ((n:ℝ) * x) +
        ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), f j e) := by
  have h₁ : (0:ℝ) ≤ 3 * ((n:ℝ) * x) := by positivity
  have h₂ : (0:ℝ) ≤ ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), f j e :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun e _ => hf j e
  rw [ENNReal.ofReal_add h₁ h₂, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun e _ => hf j e]
  congr 2
  · norm_num
  · funext j
    exact (ENNReal.ofReal_sum_of_nonneg fun e _ => hf j e).symm

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

/-- The cost of one entry at the level l, in closed form: a sum over the levels
lam ≥ l of an exponentially small factor times the chance of the gates with
the contact at the allowance (1/c₀ + 2540 K) 2^lam. -/
theorem entry_cost (hm : MarkedClocks α μ N M) {om K c Cr cr C₃ c₃ c₀ : ℝ} (hom1 : om < 1)
    (hK : 1 ≤ K) (hc : 0 < c) (hC₃ : 0 < C₃) (hc₃ : 0 < c₃) (hc₀ : 0 < c₀) (hCr : 0 < Cr)
    (hRange : ∀ (a : Time) (ζ : ℤ) (ρ : ℕ), 1 ≤ ρ → ∃ Ψ : ℕ → Set ClockField,
      (∀ e, IsLocal (box a ((2:ℝ)^e * ρ).toNNReal ζ ((2:ℝ)^e * ρ)) (Ψ e)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        (∀ᵐ ω ∂P, (∃ j : ℤ, |j - ζ| ≤ ρ ∧
            2 * (ρ:ℝ) < |rest (N ω) (marks (B ω)) a j - rest (N ω) (marks (B ω)) a ζ|) →
          ∃ e, fieldOf (N ω) (B ω) ∈ Ψ e) ∧
        ∀ e, P.real {ω | fieldOf (N ω) (B ω) ∈ Ψ e} ≤
          Cr * Real.exp (-(cr * ((2:ℝ)^e * ρ)^(1-om))))
    (hlev : ∀ (ζ : ℤ) (l J : ℕ),
      3 * ((sitesIn ζ (lvRad (K * 2^l) J)).card * Real.exp (-lvRad (K * 2^l) J)) +
        ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
          Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide (K * 2^l) j)^(1-om))) ≤
      C₃ * Real.exp (-(c₃ * lvX om (l + 9*(J+1)))))
    {t s r : Time} (hrs : r ≤ s) (hst : s ≤ t) (y a i : ℤ) {h : ℝ} (ζ : ℤ) (l : ℕ)
    (hl : c₀ * h ≤ (2:ℝ)^l) {Γ₀ Γ F : Set ClockField} (hΓ₀ : MeasurableSet Γ₀)
    (hΓ : MeasurableSet Γ) (hF : IsLocal (box r (K * 2^l).toNNReal ζ (K * 2^l)) F)
    (hFp : μ {w | clocksOf N M w ∈ F} ≤ ENNReal.ofReal (K * Real.exp (-(c * lvX om l)))) :
    μ {w | clocksOf N M w ∈ (prefixAt s ⁻¹' (Γ₀ ∩ Γ) ∩ countedField t s y a i h) ∩ F} ≤
      ∑' lam : ℕ, if l ≤ lam then
        2 * (ENNReal.ofReal (max C₃ K * Real.exp (-(min c₃ c * lvX om lam))) *
          μ ({w | prefixAt s (clocksOf N M w) ∈ Γ} ∩ ({w | prefixAt s (clocksOf N M w) ∈ Γ₀} ∩
            {w | clocksOf N M w ∈ countedField t s y a i ((1/c₀ + 2540*K) * 2^lam)})))
      else 0 := by
  have hρ : 1 ≤ K * 2^l := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ one_le_two)
  obtain ⟨Φ,hΦ0,hΦp,hmain⟩ := entry_levels hm hRange hrs hst y a i h ζ hρ (hΓ₀.inter hΓ) hF
  have hC₄ : 0 < max C₃ K := lt_max_of_lt_left hC₃
  have hc₄ : 0 < min c₃ c := lt_min hc₃ hc
  have cmp : ∀ (C' c' X : ℝ), C' ≤ max C₃ K → min c₃ c ≤ c' → 0 ≤ X →
      C' * Real.exp (-(c' * X)) ≤ max C₃ K * Real.exp (-(min c₃ c * X)) := by
    intro C' c' X h₁ h₂ hX
    have h₃ : Real.exp (-(c' * X)) ≤ Real.exp (-(min c₃ c * X)) :=
      Real.exp_le_exp.2 (by nlinarith)
    exact mul_le_mul h₁ h₃ (Real.exp_pos _).le hC₄.le
  have pJ : ∀ J, μ {w | clocksOf N M w ∈ Φ J} ≤
      ENNReal.ofReal (max C₃ K * Real.exp (-(min c₃ c * lvX om (l + 9*J)))) := by
    intro J
    cases J with
    | zero =>
      rw [hΦ0, Nat.mul_zero, Nat.add_zero]
      have := lvX_one hom1 l
      exact hFp.trans (ENNReal.ofReal_le_ofReal
        (cmp K c (lvX om l) (le_max_right _ _) (min_le_right _ _) (by linarith)))
    | succ J =>
      have := lvX_one hom1 (l + 9*(J+1))
      refine (hΦp J).trans ((ofReal_level _ (Real.exp_pos _).le J
        (fun j e => Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide (K * 2^l) j)^(1-om))))
        (fun j e => (mul_pos hCr (Real.exp_pos _)).le)).le.trans
        (ENNReal.ofReal_le_ofReal ((hlev ζ l J).trans
          (cmp C₃ c₃ _ (le_max_left _ _) (min_le_left _ _) (by linarith)))))
  have hs : ∑' J, μ {w | clocksOf N M w ∈ Φ J} ≠ ∞ := by
    have sm : Summable fun J : ℕ => max C₃ K * Real.exp (-(min c₃ c * lvX om (l + 9*J))) :=
      (lvX_summable hom1 hc₄ l).mul_left _
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((tsum_le_tsum pJ).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg (fun J => (mul_pos hC₄ (Real.exp_pos _)).le) sm).symm)
  refine (hmain hs).trans ?_
  let g : ℕ → ℝ≥0∞ := fun lam => if l ≤ lam then
    2 * (ENNReal.ofReal (max C₃ K * Real.exp (-(min c₃ c * lvX om lam))) *
      μ ({w | prefixAt s (clocksOf N M w) ∈ Γ} ∩ ({w | prefixAt s (clocksOf N M w) ∈ Γ₀} ∩
        {w | clocksOf N M w ∈ countedField t s y a i ((1/c₀ + 2540*K) * 2^lam)})))
    else 0
  have hh : h ≤ (2:ℝ)^l / c₀ := by
    rw [le_div_iff₀ hc₀]; linarith [mul_comm c₀ h]
  have step : ∀ J, 2 * (μ {w | clocksOf N M w ∈ Φ J} * μ {w | clocksOf N M w ∈
      prefixAt s ⁻¹' (Γ₀ ∩ Γ) ∩ countedField t s y a i (h + lvLoss (K * 2^l) J)}) ≤
        g (l + 9*J) := by
    intro J
    have eg : g (l + 9*J) = 2 * (ENNReal.ofReal (max C₃ K * Real.exp (-(min c₃ c * lvX om (l + 9*J)))) *
        μ ({w | prefixAt s (clocksOf N M w) ∈ Γ} ∩ ({w | prefixAt s (clocksOf N M w) ∈ Γ₀} ∩
          {w | clocksOf N M w ∈ countedField t s y a i ((1/c₀ + 2540*K) * 2^(l + 9*J))}))) := by
      simp only [g, Nat.le_add_right, ↓reduceIte]
    rw [eg]
    refine mul_le_mul' le_rfl (mul_le_mul' (pJ J) (measure_mono ?_))
    rintro w ⟨hpre,hcf⟩
    refine ⟨hpre.2,hpre.1,countedField_mono t s y a i ?_ hcf⟩
    have h₁ := lvLoss_le hρ J
    rw [lvRad_pow] at h₁
    have h₂ : (2:ℝ)^l ≤ 2^(l + 9*J) := pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _)
    have h₃ : h ≤ (2:ℝ)^(l + 9*J) / c₀ := hh.trans (div_le_div_of_nonneg_right h₂ hc₀.le)
    calc h + lvLoss (K * 2^l) J ≤ (2:ℝ)^(l + 9*J) / c₀ + 2540 * (K * 2^(l + 9*J)) :=
          add_le_add h₃ h₁
      _ = (1/c₀ + 2540*K) * 2^(l + 9*J) := by ring
  have inj : Injective fun J : ℕ => l + 9*J := fun J₁ J₂ e => by
    have e' : l + 9*J₁ = l + 9*J₂ := e
    omega
  exact (tsum_le_tsum step).trans (tsum_comp_le_tsum_of_injective inj g)

/-- L:fixed-redraw from the range cover: the cost of a failure of the list. -/
theorem redrawCost_of_range (α : unitInterval) (hR : RangeCover.{u} α) : RedrawCost.{u} α := by
  intro om hom hom1 c₀ K c hc₀ hK hc
  obtain ⟨Cr,cr,hCr,hcr,hRange⟩ := hR om hom hom1
  obtain ⟨C₃,c₃,hC₃,hc₃,-,hlev⟩ := level_chance hom hom1 hK hCr hcr
  have hC₄ : 0 < max C₃ K := lt_max_of_lt_left hC₃
  have hc₄ : 0 < min c₃ c := lt_min hc₃ hc
  obtain ⟨A,hA,habs⟩ := count_absorb hom hom1 hK hC₄ hc₄
  have hc₀' : 0 < 1/c₀ := one_div_pos.2 hc₀
  refine ⟨max A 1,1/c₀ + 2540*K,min c₃ c / 2,le_max_right _ _,by linarith,by linarith,
    half_pos hc₄,?_⟩
  intro Ω _ μ _ N M hm t s _ hst n hn a i h _ lev u z G F hTL G₀ hG₀
  obtain ⟨hk,hcount⟩ := hTL
  let cF : ℝ → Set Ω := fun h' => {w | clocksOf N M w ∈ countedField t s (n:ℤ) a i h'}
  let P : ℕ → ℝ≥0∞ := fun lam =>
    ENNReal.ofReal (max C₃ K * Real.exp (-(min c₃ c * lvX om lam)))
  let T : ℕ → Set Ω := fun lam =>
    {w | prefixAt s (clocksOf N M w) ∈ G₀} ∩ cF ((1/c₀ + 2540*K) * 2^lam)
  have hn' : (1:ℤ) ≤ (n:ℤ) := by exact_mod_cast hn
  have cae : ∀ h' : ℝ, counted N M t s n a i h' =ᵐ[μ] cF h' :=
    fun h' => counted_ae hm hst (n:ℤ) hn' a i h'
  -- a failure of the list is a failure of some entry
  have s₁ : μ (gate N M s G₀ ∩ counted N M t s n a i h ∩
      {w | fieldOf (N w) (M w) ∈ failed s G F}) ≤
      ∑' k, μ {w | clocksOf N M w ∈
        (prefixAt s ⁻¹' (G₀ ∩ G k) ∩ countedField t s (n:ℤ) a i h) ∩ F k} := by
    refine (measure_mono_ae ?_).trans (measure_iUnion_le _)
    filter_upwards [cae h] with w hw
    rintro ⟨⟨hg,hcw⟩,k,hGk,hFk⟩
    exact mem_iUnion.2 ⟨k,⟨⟨hg,hGk⟩,hw.mp hcw⟩,hFk⟩
  -- the cost of each entry
  have s₂ : ∀ k, μ {w | clocksOf N M w ∈
      (prefixAt s ⁻¹' (G₀ ∩ G k) ∩ countedField t s (n:ℤ) a i h) ∩ F k} ≤
      ∑' lam : ℕ, if lev k ≤ lam then
        2 * (P lam * μ ({w | prefixAt s (clocksOf N M w) ∈ G k} ∩ T lam)) else 0 := fun k =>
    entry_cost hm hom1 hK hc hC₃ hc₃ hc₀ hCr hRange hlev (tsub_le_self : s - u k ≤ s) hst (n:ℤ)
      a i (i + z k) (lev k) (hk k).1 hG₀ (hk k).2.1 (hk k).2.2.1 (hk k).2.2.2
  -- for one level, the entries with an open gate
  have s₄ : ∀ lam : ℕ, ∑' k, (if lev k ≤ lam then
      2 * (P lam * μ ({w | prefixAt s (clocksOf N M w) ∈ G k} ∩ T lam)) else 0) ≤
      (if c₀ * h ≤ (2:ℝ)^lam then ENNReal.ofReal (max A 1) *
        (ENNReal.ofReal (Real.exp (-(min c₃ c / 2) * (2:ℝ)^((lam:ℝ) * (1-om)))) *
          μ (gate N M s G₀ ∩ counted N M t s n a i ((1/c₀ + 2540*K) * 2^lam))) else 0) := by
    intro lam
    let B' : ℕ → Set Ω := fun k => {w | lev k ≤ lam ∧ prefixAt s (clocksOf N M w) ∈ G k}
    have e₁ : ∀ k, (if lev k ≤ lam then
        2 * (P lam * μ ({w | prefixAt s (clocksOf N M w) ∈ G k} ∩ T lam)) else 0) =
        2 * P lam * μ (B' k ∩ T lam) := by
      intro k
      by_cases hk' : lev k ≤ lam
      · have e : B' k = {w | prefixAt s (clocksOf N M w) ∈ G k} := by
          ext w; simp only [B', mem_ofPred_eq, hk', true_and]
        simp only [hk', ↓reduceIte, e, mul_assoc]
      · have e : B' k = ∅ := by
          ext w; simp only [B', mem_ofPred_eq, hk', false_and, mem_empty_iff_false]
        simp only [hk', ↓reduceIte, e, empty_inter, measure_empty, mul_zero]
    simp only [e₁]
    rw [ENNReal.tsum_mul_left]
    by_cases hlam : c₀ * h ≤ (2:ℝ)^lam
    · simp only [hlam, ↓reduceIte]
      have hBm : ∀ k, MeasurableSet (B' k) := fun k =>
        (MeasurableSet.const _).inter (clocks_meas hm (restart_meas (fun _ => s) (hk k).2.1))
      have cb := count_bound μ (T lam) B' hBm (lvCount K lam)
        (fun w => encard_levels (hcount (prefixAt s (clocksOf N M w))) lam)
      have eT : μ (T lam) =
          μ (gate N M s G₀ ∩ counted N M t s n a i ((1/c₀ + 2540*K) * 2^lam)) := by
        refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
        filter_upwards [cae ((1/c₀ + 2540*K) * 2^lam)] with w hw
        exact ⟨fun g => ⟨g.1,hw.mpr g.2⟩,fun g => ⟨g.1,hw.mp g.2⟩⟩
      have num := habs lam
      have e₂ : (2:ℝ≥0∞) * P lam * ((lvCount K lam : ℝ≥0∞) * μ (T lam)) =
          ENNReal.ofReal (2 * (max C₃ K * Real.exp (-(min c₃ c * lvX om lam))) *
            (lvCount K lam : ℝ)) * μ (T lam) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
        simp only [P]
        ring
      have e₃ : ENNReal.ofReal (max A 1 * Real.exp (-(min c₃ c / 2 * lvX om lam))) =
          ENNReal.ofReal (max A 1) *
            ENNReal.ofReal (Real.exp (-(min c₃ c / 2) * (2:ℝ)^((lam:ℝ) * (1-om)))) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        congr 3
        unfold lvX
        ring
      calc 2 * P lam * ∑' k, μ (B' k ∩ T lam)
          ≤ 2 * P lam * ((lvCount K lam : ℝ≥0∞) * μ (T lam)) := mul_le_mul' le_rfl cb
        _ = ENNReal.ofReal (2 * (max C₃ K * Real.exp (-(min c₃ c * lvX om lam))) *
              (lvCount K lam : ℝ)) * μ (T lam) := e₂
        _ ≤ ENNReal.ofReal (max A 1 * Real.exp (-(min c₃ c / 2 * lvX om lam))) * μ (T lam) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (num.trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))) le_rfl
        _ = ENNReal.ofReal (max A 1) *
              (ENNReal.ofReal (Real.exp (-(min c₃ c / 2) * (2:ℝ)^((lam:ℝ) * (1-om)))) *
                μ (gate N M s G₀ ∩ counted N M t s n a i ((1/c₀ + 2540*K) * 2^lam))) := by
            rw [e₃, eT, mul_assoc]
    · have z₀ : ∀ k, μ (B' k ∩ T lam) = 0 := fun k => by
        have e : B' k = ∅ := by
          ext w
          simp only [B', mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro hle
          exact absurd ((hk k).1.trans (pow_le_pow_right₀ one_le_two hle)) hlam
        rw [e, empty_inter, measure_empty]
      simp only [z₀, tsum_zero, mul_zero, hlam, ↓reduceIte, le_refl]
  calc μ (gate N M s G₀ ∩ counted N M t s n a i h ∩ {w | fieldOf (N w) (M w) ∈ failed s G F})
      ≤ ∑' k, μ {w | clocksOf N M w ∈
          (prefixAt s ⁻¹' (G₀ ∩ G k) ∩ countedField t s (n:ℤ) a i h) ∩ F k} := s₁
    _ ≤ ∑' k, ∑' lam : ℕ, (if lev k ≤ lam then
          2 * (P lam * μ ({w | prefixAt s (clocksOf N M w) ∈ G k} ∩ T lam)) else 0) :=
        tsum_le_tsum s₂
    _ = ∑' lam : ℕ, ∑' k, (if lev k ≤ lam then
          2 * (P lam * μ ({w | prefixAt s (clocksOf N M w) ∈ G k} ∩ T lam)) else 0) :=
        tsum_comm
    _ ≤ ∑' lam : ℕ, (if c₀ * h ≤ (2:ℝ)^lam then ENNReal.ofReal (max A 1) *
          (ENNReal.ofReal (Real.exp (-(min c₃ c / 2) * (2:ℝ)^((lam:ℝ) * (1-om)))) *
            μ (gate N M s G₀ ∩ counted N M t s n a i ((1/c₀ + 2540*K) * 2^lam))) else 0) :=
        tsum_le_tsum s₄
    _ = _ := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext lam
        split_ifs
        · rfl
        · rw [mul_zero]

end Competition

/-- RedrawFromCover, given the range cover from the local cover. -/
theorem redrawFromCover_of_range (h : RangeFromCover.{u}) : RedrawFromCover.{u} :=
  fun α hα hc => Competition.redrawCost_of_range α (h α hα hc)

end TetrominoDeposition.Cell
