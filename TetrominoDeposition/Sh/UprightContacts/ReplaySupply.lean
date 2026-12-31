/-
Le Chen. I5. The cost of local failures for integer prices. Book, Chapter 20. Adapted
from Q7.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.ReplayDefs
public import TetrominoDeposition.Sh.Maxima
public import TetrominoDeposition.Sh.Scores
public import TetrominoDeposition.Sh.UprightContacts.Replay.Levels
public import TetrominoDeposition.Sh.UprightContacts.Replay.Weights
public import TetrominoDeposition.Cell.RedrawClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Function Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright

open Graphical IntegerContacts Cell.SpatialTest Cell.Competition
open Cell (ClockField fieldOf)
open Cell.Redraw (prefixAt gate failed TestList)

universe u

namespace Replay

/-- Clocks with the constant mark. -/
lemma full_clocks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (h : Clocks P N) : MarkedClocks 1 P N (fun _ => full) := by
  have inj : Injective fun j : ℤ × ℕ => (Encodable.encode j : ℤ) :=
    Nat.cast_injective.comp Encodable.encode_injective
  refine ⟨h, measurable_const, indepFun_const_right _ _,
    (h.2.2.1.comp (fun _ _ => true) (fun _ => measurable_const)).precomp inj,
    fun j => ⟨aemeasurable_const, ?_⟩⟩
  simp [Measure.map_const, bernoulliMeasure_one, full]

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts}

/-- The cost of one test of level l, as a sum over the levels above it. -/
theorem test_cost (hm : MarkedClocks 1 μ N (fun _ => full)) {om K c Cr cr C₃ c₃ c₀ : ℝ}
    (hom1 : om < 1) (hK : 1 ≤ K) (hc : 0 < c) (hC₃ : 0 < C₃) (hc₃ : 0 < c₃) (hc₀ : 0 < c₀)
    (hCr : 0 < Cr)
    (hRange : ∀ (a : Time) (ζ : ℤ) (ρ : ℕ), 1 ≤ ρ → ∃ Ψ : ℕ → Set ClockField,
      (∀ e, IsLocal (box a ((2:ℝ)^e * ρ).toNNReal ζ ((2:ℝ)^e * ρ)) (Ψ e)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        (∀ᵐ ω ∂P, (∃ j : ℤ, |j - ζ| ≤ ρ ∧
            2 * (ρ:ℝ) < |continuation (N ω) a j - continuation (N ω) a ζ|) →
          ∃ e, fieldOf (N ω) full ∈ Ψ e) ∧
        ∀ e, P.real {ω | fieldOf (N ω) full ∈ Ψ e} ≤
          Cr * Real.exp (-(cr * ((2:ℝ)^e * ρ)^(1-om))))
    (hlev : ∀ (ζ : ℤ) (l J : ℕ),
      3 * ((sitesIn ζ (lvRad (K * 2^l) J)).card * Real.exp (-lvRad (K * 2^l) J)) +
        ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)),
          Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide (K * 2^l) j)^(1-om))) ≤
      C₃ * Real.exp (-(c₃ * lvX om (l + 9*(J+1)))))
    {t s r : Time} (hs0 : 0 < s) (hrs : r ≤ s) (hst : s ≤ t) (A B : Sources) (a : ℤ) (k : ℕ)
    {h : ℝ} (ζ : ℤ) (l : ℕ) (hl : c₀ * h ≤ (2:ℝ)^l) {G F : Set ClockField} (hG : MeasurableSet G)
    (hF : IsLocal (box r (K * 2^l).toNNReal ζ (K * 2^l)) F)
    (hFp : μ {w | fieldOf (N w) full ∈ F} ≤ ENNReal.ofReal (K * Real.exp (-(c * lvX om l)))) :
    (∫⁻ w in gate N (fun _ => full) s G ∩ {w | fieldOf (N w) full ∈ F},
        IntegerContacts.weight (N w) t A B a h k s ∂μ) ≤
      ∑' lam : ℕ, if l ≤ lam then
        2 * (ENNReal.ofReal (max C₃ K * Real.exp (-(min c₃ c * lvX om lam))) *
          ∫⁻ w in gate N (fun _ => full) s G,
            IntegerContacts.weight (N w) t A B a ((1/c₀ + 2540*K) * 2^lam) k s ∂μ)
      else 0 := by
  have hρ : 1 ≤ K * 2^l := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ one_le_two)
  obtain ⟨Φ,hΦ0,-,hΦp,hmain⟩ := bar_levels hm pathMaxima scoreMaxima hRange hs0 hrs hst ζ hρ hF
  have hC₄ : 0 < max C₃ K := lt_max_of_lt_left hC₃
  have hc₄ : 0 < min c₃ c := lt_min hc₃ hc
  have cmp : ∀ (C' c' X : ℝ), C' ≤ max C₃ K → min c₃ c ≤ c' → 0 ≤ X →
      C' * Real.exp (-(c' * X)) ≤ max C₃ K * Real.exp (-(min c₃ c * X)) := by
    intro C' c' X h₁ h₂ hX
    have h₃ : Real.exp (-(c' * X)) ≤ Real.exp (-(min c₃ c * X)) :=
      Real.exp_le_exp.2 (by nlinarith)
    exact mul_le_mul h₁ h₃ (Real.exp_pos _).le hC₄.le
  have pJ : ∀ J, μ {w | fieldOf (N w) full ∈ Φ J} ≤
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
  have hs : ∑' J, μ {w | fieldOf (N w) full ∈ Φ J} ≠ ∞ := by
    have sm : Summable fun J : ℕ => max C₃ K * Real.exp (-(min c₃ c * lvX om (l + 9*J))) :=
      (lvX_summable hom1 hc₄ l).mul_left _
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((tsum_le_tsum pJ).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg (fun J => (mul_pos hC₄ (Real.exp_pos _)).le) sm).symm)
  have split := largest_integral μ (fun J => {w | fieldOf (N w) full ∈ Φ J})
    (gate N (fun _ => full) s G) (fun w => IntegerContacts.weight (N w) t A B a h k s) hs
  rw [hΦ0] at split
  refine split.trans ?_
  let g : ℕ → ℝ≥0∞ := fun lam => if l ≤ lam then
    2 * (ENNReal.ofReal (max C₃ K * Real.exp (-(min c₃ c * lvX om lam))) *
      ∫⁻ w in gate N (fun _ => full) s G,
        IntegerContacts.weight (N w) t A B a ((1/c₀ + 2540*K) * 2^lam) k s ∂μ) else 0
  have hh : h ≤ (2:ℝ)^l / c₀ := by
    rw [le_div_iff₀ hc₀]; linarith [mul_comm c₀ h]
  have step : ∀ J, (∫⁻ w in {w | w ∈ {w | fieldOf (N w) full ∈ Φ J} ∩
      {x | ∀ J', J < J' → x ∉ {w | fieldOf (N w) full ∈ Φ J'}} ∧ w ∈ gate N (fun _ => full) s G},
        IntegerContacts.weight (N w) t A B a h k s ∂μ) ≤ g (l + 9*J) := by
    intro J
    refine (hmain J G hG A B a k h).trans ?_
    simp only [g, Nat.le_add_right, ↓reduceIte]
    refine mul_le_mul' le_rfl (mul_le_mul' (pJ J) (lintegral_mono fun w =>
      weight_mono _ t s A B a k ?_))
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

/-- The number of tests up to a level, summed as weights. -/
lemma level_count {K : ℝ} {lev : ℕ → ℕ}
    (hcount : ∀ j : ℕ, {k | lev k = j}.encard ≤ ((⌈K * (1 + (2:ℝ)^j)^K⌉₊ : ℕ) : ℕ∞))
    (lam : ℕ) (v : ℝ≥0∞) : ∑' k, (if lev k ≤ lam then v else 0) ≤ (lvCount K lam : ℝ≥0∞) * v := by
  have h := encard_levels (K := K) (lev := lev) (G := fun _ => univ) (x := fun _ _ => 0)
    (fun j => by simpa using hcount j) lam
  simp only [mem_univ, and_true] at h
  have e : (fun k => if lev k ≤ lam then v else 0) = {k | lev k ≤ lam}.indicator (fun _ => v) := by
    funext k
    by_cases hk : lev k ≤ lam <;> simp [hk]
  rw [e, ← tsum_subtype, ENNReal.tsum_const]
  refine mul_le_mul' ?_ le_rfl
  exact (ENat.toENNReal_le.2 h).trans_eq (by simp)

end Replay

open Replay

/-- The local redraw, from the cover of the range of the free scores. -/
theorem replayEstimate_of_range (hR : BarRange.{u}) : ReplayEstimate.{u} := by
  intro om hom hom1 c₀ K c hc₀ hK hc
  obtain ⟨Cr,cr,hCr,hcr,hRange⟩ := hR om hom hom1
  obtain ⟨C₃,c₃,hC₃,hc₃,-,hlev⟩ := level_chance hom hom1 hK hCr hcr
  have hC₄ : 0 < max C₃ K := lt_max_of_lt_left hC₃
  have hc₄ : 0 < min c₃ c := lt_min hc₃ hc
  obtain ⟨J,hJ,habs⟩ := Cell.Competition.count_absorb hom hom1 hK hC₄ hc₄
  have hc₀' : 0 < 1/c₀ := one_div_pos.2 hc₀
  refine ⟨max J 1,1/c₀ + 2540*K,min c₃ c / 2,le_max_right _ _,by linarith,by linarith,
    half_pos hc₄,?_⟩
  intro Ω _ P _ N hN t s hs0 hst A B _ a i k h _ lev u z F hTL G hG
  have hm := full_clocks hN
  obtain ⟨hk,hcount⟩ := hTL
  have hcount' : ∀ j : ℕ, {k | lev k = j}.encard ≤ ((⌈K * (1 + (2:ℝ)^j)^K⌉₊ : ℕ) : ℕ∞) :=
    fun j => by simpa using hcount (fun _ _ => 0) j
  change (∫⁻ w in gate N (fun _ => full) s G ∩
      {w | fieldOf (N w) full ∈ failed s (fun _ => univ) F},
        IntegerContacts.weight (N w) t A B a h k s ∂P) ≤
    ∑' j : ℕ, if h ≤ (1/c₀ + 2540*K) * 2^j then
      ENNReal.ofReal (max J 1 * Real.exp (-(min c₃ c / 2) * ((2 : ℝ)^j)^(1-om))) *
        (∫⁻ w in gate N (fun _ => full) s G,
          IntegerContacts.weight (N w) t A B a ((1/c₀ + 2540*K) * 2^j) k s ∂P) else 0
  let I : ℕ → ℝ≥0∞ := fun lam => ∫⁻ w in gate N (fun _ => full) s G,
    IntegerContacts.weight (N w) t A B a ((1/c₀ + 2540*K) * 2^lam) k s ∂P
  let p : ℕ → ℝ≥0∞ := fun lam =>
    ENNReal.ofReal (max C₃ K * Real.exp (-(min c₃ c * lvX om lam)))
  -- a failure of the list is a failure of some test
  have s₁ : (∫⁻ w in gate N (fun _ => full) s G ∩
      {w | fieldOf (N w) full ∈ failed s (fun _ => univ) F},
        IntegerContacts.weight (N w) t A B a h k s ∂P) ≤
      ∑' q, ∫⁻ w in gate N (fun _ => full) s G ∩ {w | fieldOf (N w) full ∈ F q},
        IntegerContacts.weight (N w) t A B a h k s ∂P := by
    refine (lintegral_mono_set ?_).trans (lintegral_iUnion_le _ _)
    rintro w ⟨hg,q,-,hq⟩
    exact mem_iUnion.2 ⟨q,hg,hq⟩
  have s₂ : ∀ q, (∫⁻ w in gate N (fun _ => full) s G ∩ {w | fieldOf (N w) full ∈ F q},
      IntegerContacts.weight (N w) t A B a h k s ∂P) ≤
      ∑' lam : ℕ, if lev q ≤ lam then 2 * (p lam * I lam) else 0 := fun q =>
    test_cost hm hom1 hK hc hC₃ hc₃ hc₀ hCr hRange hlev hs0 (tsub_le_self : s - u q ≤ s) hst
      A B a k (i + z q) (lev q) (hk q).1 hG (hk q).2.2.1 (hk q).2.2.2
  -- for one level, the number of tests is absorbed by half of the exponent
  have s₃ : ∀ lam : ℕ, ∑' q, (if lev q ≤ lam then 2 * (p lam * I lam) else 0) ≤
      if h ≤ (1/c₀ + 2540*K) * 2^lam then
        ENNReal.ofReal (max J 1 * Real.exp (-(min c₃ c / 2) * ((2 : ℝ)^lam)^(1-om))) * I lam
      else 0 := by
    intro lam
    by_cases hlam : h ≤ (1/c₀ + 2540*K) * 2^lam
    · simp only [hlam, ↓reduceIte]
      have num := habs lam
      refine (level_count hcount' lam _).trans ?_
      calc (lvCount K lam : ℝ≥0∞) * (2 * (p lam * I lam))
          = ENNReal.ofReal (2 * (max C₃ K * Real.exp (-(min c₃ c * lvX om lam))) *
              (lvCount K lam : ℝ)) * I lam := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
            simp only [p]
            ring
        _ ≤ _ := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            rw [neg_mul, ← lvX_eq]
            exact num.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have z₀ : ∀ q, ¬ lev q ≤ lam := by
        intro q hq
        refine hlam ?_
        have h₁ := (hk q).1.trans (pow_le_pow_right₀ (one_le_two (α := ℝ)) hq)
        have h₂ : h ≤ 1/c₀ * 2^lam := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hc₀]
          linarith only [h₁, mul_comm c₀ h]
        have h₃ : 0 ≤ 2540*K * (2:ℝ)^lam := by positivity
        linarith only [h₂, h₃]
      simp only [z₀, hlam, ↓reduceIte, tsum_zero, le_refl]
  exact (s₁.trans (tsum_le_tsum s₂)).trans
    (tsum_comm.le.trans (tsum_le_tsum s₃))

/-- The local spatial tests give the redraw estimate for integer prices. -/
theorem replayEstimateSupply : ReplayEstimateSupply.{u} :=
  fun h => replayEstimate_of_range (barRange h)

end TetrominoDeposition.Sh.Upright
