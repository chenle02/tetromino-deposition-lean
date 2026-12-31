/-
Le Chen. The mean bond difference of two real flows on the same clocks is non-increasing in
time, for a jointly stationary pair of starting profiles. Pathwise window bound, mean over the
product law, stationarity, and the window length to infinity. Book, Chapter 14. (M4f).
-/
module

public import TetrominoDeposition.Speed.CostMean
public import TetrominoDeposition.Speed.EvolvedStationary

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
  {ρ : Measure Pair} [IsProbabilityMeasure ρ]

/-- The real growth bound of one outside bond. -/
def bondBound (n : Counts) (t : Time) (p : Pair) (i : ℤ) : ℝ :=
  bondDiff p.1 p.2 i +
    (2 * gradMass p.1 (i+1) (depthAt n t (i+1)) + depthAt n t (i+1)) +
    (2 * gradMass p.1 i (depthAt n t i) + depthAt n t i) +
    (2 * gradMass p.2 (i+1) (depthAt n t (i+1)) + depthAt n t (i+1)) +
    (2 * gradMass p.2 i (depthAt n t i) + depthAt n t i)

lemma bondBound_nonneg (n : Counts) (t : Time) (p : Pair) (i : ℤ) : 0 ≤ bondBound n t p i := by
  unfold bondBound
  have := bondDiff_nonneg p.1 p.2 i
  have := gradMass_nonneg p.1 (i+1) (depthAt n t (i+1))
  have := gradMass_nonneg p.1 i (depthAt n t i)
  have := gradMass_nonneg p.2 (i+1) (depthAt n t (i+1))
  have := gradMass_nonneg p.2 i (depthAt n t i)
  positivity

lemma ofReal_growth (h : Profile ℝ) (y : ℤ) (D : ℕ) :
    ENNReal.ofReal (2 * gradMass h y D + D) =
      2 * ENNReal.ofReal (gradMass h y D) + (D : ℝ≥0∞) := by
  rw [ENNReal.ofReal_add (by have := gradMass_nonneg h y D; positivity) (Nat.cast_nonneg _),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]

lemma ofReal_sum5 {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) : ENNReal.ofReal (a + b + c + d + e) = ENNReal.ofReal a + ENNReal.ofReal b +
      ENNReal.ofReal c + ENNReal.ofReal d + ENNReal.ofReal e := by
  rw [ENNReal.ofReal_add (by linarith) he, ENNReal.ofReal_add (by linarith) hd,
    ENNReal.ofReal_add (by linarith) hc, ENNReal.ofReal_add ha hb]

lemma growth_nonneg (h : Profile ℝ) (y : ℤ) (D : ℕ) : (0:ℝ) ≤ 2 * gradMass h y D + D := by
  have := gradMass_nonneg h y D
  positivity

lemma ofReal_bondBound (N : Ω → Counts) (t : Time) (z : Pair × Ω) (i : ℤ) :
    ENNReal.ofReal (bondBound (N z.2) t z.1 i) ≤ bondE N t i z := by
  unfold bondBound
  rw [ofReal_sum5 (bondDiff_nonneg _ _ _) (growth_nonneg _ _ _) (growth_nonneg _ _ _)
    (growth_nonneg _ _ _) (growth_nonneg _ _ _),
    ofReal_growth, ofReal_growth, ofReal_growth, ofReal_growth]
  unfold bondE growthE massAt
  simp only [side, ite_true, Bool.false_eq_true, ite_false]
  gcongr
  calc ENNReal.ofReal (bondDiff z.1.1 z.1.2 i)
      ≤ ENNReal.ofReal (|grad z.1.1 i| + |grad z.1.2 i|) := by
        refine ENNReal.ofReal_le_ofReal ?_
        unfold bondDiff grad
        calc |z.1.1 (i + 1) - z.1.2 (i + 1) - (z.1.1 i - z.1.2 i)|
            = |(z.1.1 (i + 1) - z.1.1 i) - (z.1.2 (i + 1) - z.1.2 i)| := by ring_nf
          _ ≤ _ := abs_sub _ _
    _ = _ := ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)

/-- The pathwise window bound in cost form. -/
lemma window_cost {z : Pair × Ω} (hn : good (N z.2)) (hd : exactDepth (N z.2)) (L : ℕ)
    {s t : Time} (hst : s ≤ t) :
    ENNReal.ofReal (windowSum L (flowOf (N z.2) (B z.2) z.1.1 t)
        (flowOf (N z.2) (B z.2) z.1.2 t)) ≤
      ENNReal.ofReal (windowSum L (flowOf (N z.2) (B z.2) z.1.1 s)
        (flowOf (N z.2) (B z.2) z.1.2 s)) + costE N s t L z := by
  set n := N z.2
  set M := bondBound n t z.1 (-(L:ℤ)-1) + bondBound n t z.1 L
  have h1 := bondBound_nonneg n t z.1 (-(L:ℤ)-1)
  have h2 := bondBound_nonneg n t z.1 L
  have hM : ∀ r ∈ Icc s t,
      bondDiff (flowOf n (B z.2) z.1.1 r) (flowOf n (B z.2) z.1.2 r) (-(L:ℤ)-1) ≤ M ∧
      bondDiff (flowOf n (B z.2) z.1.1 r) (flowOf n (B z.2) z.1.2 r) L ≤ M := by
    intro r hr
    exact ⟨le_trans (bond_growth hn hd z.1.1 z.1.2 hr.2 _)
        (show bondBound n t z.1 _ ≤ M from le_add_of_nonneg_right h2),
      le_trans (bond_growth hn hd z.1.1 z.1.2 hr.2 _)
        (show bondBound n t z.1 _ ≤ M from le_add_of_nonneg_left h1)⟩
  have hw := window_path hn (B z.2) z.1.1 z.1.2 L hst M hM
  have c1 := ring_count hn.1 (-(L:ℤ)) hst
  have c2 := ring_count hn.1 (L:ℤ) hst
  have hW0 : 0 ≤ windowSum L (flowOf n (B z.2) z.1.1 s) (flowOf n (B z.2) z.1.2 s) :=
    Finset.sum_nonneg fun _ _ => bondDiff_nonneg _ _ _
  refine (ENNReal.ofReal_le_ofReal hw).trans ?_
  rw [ENNReal.ofReal_add hW0 (by positivity)]
  gcongr
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add h1 h2, mul_comm]
  unfold costE
  gcongr
  · rw [← Nat.cast_add, ENNReal.ofReal_natCast, ← Nat.cast_add]
    exact_mod_cast Nat.add_le_add c1 c2
  · exact ofReal_bondBound N t z _
  · exact ofReal_bondBound N t z _

/-- The window sum, as a sum of bond terms, is a.e. measurable. -/
lemma window_aemeasurable (hc : MarkedClocks α P N B) (r : Time) (L : ℕ) :
    AEMeasurable (fun z : Pair × Ω => ENNReal.ofReal (windowSum L
      (flowOf (N z.2) (B z.2) z.1.1 r) (flowOf (N z.2) (B z.2) z.1.2 r))) (ρ.prod P) := by
  unfold windowSum
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun i _ => bondDiff_nonneg _ _ i]
  exact Finset.aemeasurable_fun_sum _ fun i _ =>
    ENNReal.measurable_ofReal.comp_aemeasurable
      (evolvedBond_aemeasurable (ρ := ρ) (P := P) hc r i)

lemma bondMean_lt_top (hρ : JointlyStationary ρ) (c : Bool) : bondMean ρ c < ∞ := by
  have hi : Integrable (fun p : Pair => grad (side c p) 0) ρ := by
    cases c
    · exact hρ.2.2
    · exact hρ.2.1
  have hfin := hi.2
  unfold HasFiniteIntegral at hfin
  simp only [Real.eNorm_eq_ofReal_abs] at hfin
  exact hfin

lemma depthConst_lt_top (s t : Time) : depthConst s t < ∞ := by
  unfold depthConst
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.one_lt_top⟩), ENNReal.ofReal_lt_top⟩

lemma pairConst_lt_top (hρ : JointlyStationary ρ) (s t : Time) : pairConst ρ s t < ∞ := by
  have h1 := bondMean_lt_top hρ true
  have h2 := bondMean_lt_top hρ false
  have h3 := depthConst_lt_top s t
  have f : ∀ m : ℝ≥0∞, m < ∞ → 2 * ((4 * m + 1) * depthConst s t) < ∞ := fun m hm =>
    ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.mul_lt_top (ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hm, ENNReal.one_lt_top⟩) h3)
  unfold pairConst
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top
    (ENNReal.add_lt_top.2 ⟨h1, h2⟩) ENNReal.coe_lt_top, f _ h1⟩, f _ h2⟩

/-- From 2L a ≤ 2L b + C for every L ≥ 1 with C finite, a ≤ b. -/
lemma le_of_window {a b C : ℝ≥0∞} (hC : C < ∞)
    (h : ∀ L : ℕ, 1 ≤ L → (2 * L : ℝ≥0∞) * a ≤ (2 * L : ℝ≥0∞) * b + C) : a ≤ b := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  lift C to ℝ≥0 using hC.ne
  obtain ⟨L, hL⟩ := exists_nat_ge ((C : ℝ) / (2 * ε) + 1)
  have hL1 : 1 ≤ L := by
    have : (0:ℝ) ≤ (C : ℝ) / (2 * ε) := by positivity
    exact_mod_cast (show (1:ℝ) ≤ L by linarith)
  have hCe : (C : ℝ≥0∞) ≤ (2 * L : ℝ≥0∞) * ε := by
    have : (C : ℝ) ≤ 2 * L * ε := by
      have hε' : (0:ℝ) < ε := hε
      have := (div_le_iff₀ (by positivity : (0:ℝ) < 2 * ε)).mp
        (show (C : ℝ) / (2 * ε) ≤ L by linarith)
      linarith
    have : (C : ℝ≥0) ≤ 2 * L * ε := by exact_mod_cast this
    exact_mod_cast this
  have h2L : (2 * L : ℝ≥0∞) ≠ 0 := by
    have : (L : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    exact mul_ne_zero two_ne_zero this
  have h2L' : (2 * L : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.natCast_ne_top L)
  rw [← ENNReal.mul_le_mul_iff_right h2L h2L', mul_add]
  exact (h L hL1).trans (add_le_add le_rfl hCe)

/-- The contraction at the level of the flow: the mean bond difference is
non-increasing in time. -/
theorem flow_contraction (hc : MarkedClocks α P N B) (hρ : JointlyStationary ρ)
    {s t : Time} (hst : s ≤ t) :
    ∫⁻ z, ENNReal.ofReal (evolvedBond N B t 0 z) ∂(ρ.prod P) ≤
      ∫⁻ z, ENNReal.ofReal (evolvedBond N B s 0 z) ∂(ρ.prod P) := by
  refine le_of_window (mul_lt_top' (pairConst_lt_top hρ s t)) fun L _ => ?_
  rw [← window_mean hc hρ t L, ← window_mean hc hρ s L]
  calc ∫⁻ z, ENNReal.ofReal (windowSum L (flowOf (N z.2) (B z.2) z.1.1 t)
          (flowOf (N z.2) (B z.2) z.1.2 t)) ∂(ρ.prod P)
      ≤ ∫⁻ z, (ENNReal.ofReal (windowSum L (flowOf (N z.2) (B z.2) z.1.1 s)
          (flowOf (N z.2) (B z.2) z.1.2 s)) + costE N s t L z) ∂(ρ.prod P) := by
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (search_event hc.1)] with z hz
        exact window_cost hz.1 hz.2 L hst
    _ = _ + _ := lintegral_add_left' (window_aemeasurable hc s L) _
    _ ≤ _ := add_le_add le_rfl (cost_mean hc.1 hst hρ L)
  where mul_lt_top' {x : ℝ≥0∞} (hx : x < ∞) : 4 * x < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofNat_lt_top hx

end TetrominoDeposition.Speed
