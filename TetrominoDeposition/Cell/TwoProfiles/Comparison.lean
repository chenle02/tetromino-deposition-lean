/-
Le Chen. The gradient comparison from a start reaching both ends. Book, Chapter 15 (variation
between the ends). The construction of the start is the interface `BothEnds`.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Stationary
public import TetrominoDeposition.Cell.TwoProfiles.Truncation
public import TetrominoDeposition.Cell.TwoProfilesTarget
public import TetrominoDeposition.Cell.FixedVarianceSites
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Finset

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell Endgame

universe u

/-- Comparisons in the form used by, at one age t: an event A and a start x, both read from the
clocks, |x| ≤ R; on A the start reaches 0 and m and the losses of its routes from the flat
maxima are at most D; the mean of D on A is at most Dbar and A fails with probability at most
ε. -/
def BothEnds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts)
    (M : Ω → Bits) (t : Time) (m R : ℕ) (Dbar ε : ℝ) : Prop :=
  ∃ (A : Set Ω) (x : Ω → ℤ) (D : Ω → ℝ), MeasurableSet A ∧ Measurable x ∧
    (∀ ω, |x ω| ≤ R) ∧ Integrable D P ∧
    (∀ ω ∈ A, good (N ω) ∧
      passage (N ω) (marks (M ω)) 0 t (x ω) 0 ≠ ⊥ ∧
      passage (N ω) (marks (M ω)) 0 t (x ω) m ≠ ⊥ ∧
      height (N ω) (M ω) t 0 0 - fromStart (N ω) (marks (M ω)) t (x ω) 0 ≤ D ω ∧
      height (N ω) (M ω) t m 0 - fromStart (N ω) (marks (M ω)) t (x ω) m ≤ D ω) ∧
    (∫ ω in A, D ω ∂P) ≤ Dbar ∧ P.real Aᶜ ≤ ε

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {σ : Measure (Profile ℝ)} [IsProbabilityMeasure σ] {v₀ : ℝ}

/-- E:fixed-profiles from a start reaching both ends. F bounds the mean flat
shortfall below t·v(0), K the second moments of U = G − H on [0,m]; l > 0 is
free (Cauchy–Schwarz). -/
theorem comparison (hm : MarkedClocks α P N M) (hσ : StationaryRoughness.{u} α v₀ σ)
    (t : Time) {m R : ℕ} (hm1 : 1 ≤ m) {Dbar ε F K l : ℝ} (hl : 0 < l)
    (hb : BothEnds P N M t m R Dbar ε)
    (hF : ∀ k : ℤ, (t:ℝ) * v₀ - F ≤ ∫ ω, height (N ω) (M ω) t k 0 ∂P)
    (hK : ∀ k : ℕ, k ≤ m →
      Integrable (fun p : Ω × Profile ℝ =>
        (height (N p.1) (M p.1) t k p.2 - height (N p.1) (M p.1) t k 0) ^ 2) (P.prod σ) ∧
      (∫ p, (height (N p.1) (M p.1) t k p.2 - height (N p.1) (M p.1) t k 0) ^ 2
        ∂P.prod σ) ≤ K) :
    let G := fun (i : ℤ) (p : Ω × Profile ℝ) => height (N p.1) (M p.1) t i p.2
    let H := fun (i : ℤ) (p : Ω × Profile ℝ) => height (N p.1) (M p.1) t i 0
    ∀ i : ℤ,
      let Z := fun p => (G (i+1) p - G i p) - (H (i+1) p - H i p)
      Integrable Z (P.prod σ) ∧
        (∫ p, |Z p| ∂P.prod σ) ≤
          (2 * F + 4 * Dbar + (2 * m + 2) * ((l * K + ε / l) / 2)) / m := by
  intro G H i Z
  obtain ⟨-, -, hshift, hmean, -, -, hinv⟩ := hσ
  obtain ⟨-, hgain⟩ := hinv Ω P N M hm t
  set μ := P.prod σ with hμ
  set τ := (l * K + ε / l) / 2 with hτ
  let U := fun (k : ℤ) (p : Ω × Profile ℝ) => G k p - H k p
  -- integrability of the pieces
  have hX : ∀ k : ℤ, Integrable (fun p : Ω × Profile ℝ => p.2 k) μ :=
    fun k => (hmean k).1.comp_snd P
  have hG : ∀ k : ℤ, Integrable (G k) μ := fun k =>
    (((hgain k).1).add (hX k)).congr
      (Filter.Eventually.of_forall fun p => by simp [G])
  have hHP : ∀ k : ℤ, Integrable (fun ω => height (N ω) (M ω) t k 0) P := fun k =>
    (FixedVariance.site_integrable hm t k).congr (FixedVariance.site_eq hm t k).symm
  have hH : ∀ k : ℤ, Integrable (H k) μ := fun k => (hHP k).comp_fst σ
  have hU : ∀ k : ℤ, Integrable (U k) μ := fun k => (hG k).sub (hH k)
  have hZk : ∀ k : ℤ, Integrable
      (fun p => (G (k+1) p - G k p) - (H (k+1) p - H k p)) μ :=
    fun k => ((hG (k+1)).sub (hG k)).sub ((hH (k+1)).sub (hH k))
  refine ⟨hZk i, ?_⟩
  -- stationarity: every site has the mean of site 0
  have hstat : ∀ k : ℤ, (∫ p, |(G (k+1) p - G k p) - (H (k+1) p - H k p)| ∂μ) =
      ∫ p, |(G (0+1) p - G 0 p) - (H (0+1) p - H 0 p)| ∂μ :=
    fun k => abs_incr_eq hm hshift t k
  -- the mean of U
  have hGmean : ∀ k : ℤ, (∫ p, G k p ∂μ) = (t:ℝ) * v₀ := fun k => by
    have h1 := (hgain k).2
    have h2 : (∫ p, p.2 k ∂μ) = 0 := by
      rw [hμ, integral_fun_snd (fun X : Profile ℝ => X k), (hmean k).2, smul_zero]
    have h3 : (∫ p, G k p ∂μ) = (∫ p, (G k p - p.2 k) ∂μ) + ∫ p, p.2 k ∂μ := by
      rw [← integral_add ((hgain k).1) (hX k)]; congr 1; funext p; ring
    rw [h3, h2, add_zero]; exact h1
  have hHmean : ∀ k : ℤ, (∫ p, H k p ∂μ) = ∫ ω, height (N ω) (M ω) t k 0 ∂P := fun k => by
    rw [hμ, integral_fun_fst (fun ω => height (N ω) (M ω) t k 0), probReal_univ, one_smul]
  have hUmean : ∀ k : ℤ, (∫ p, U k p ∂μ) ≤ F := fun k => by
    rw [integral_sub (hG k) (hH k), hGmean k, hHmean k]; linarith [hF k]
  -- the event on the product
  obtain ⟨A, x, D, hA, hx, hR, hD, hgood, hDbar, hε⟩ := hb
  set S : Set (Ω × Profile ℝ) := Prod.fst ⁻¹' A with hS
  have hSm : MeasurableSet S := measurable_fst hA
  have hSc : μ.real Sᶜ ≤ ε := by
    have : Sᶜ = Aᶜ ×ˢ (univ : Set (Profile ℝ)) := by ext p; simp [hS]
    rw [this, Measure.real, Measure.prod_prod, measure_univ, mul_one]
    exact hε
  -- the cost off the event
  have hoff : ∀ k : ℕ, k ≤ m → (∫ p in Sᶜ, |U k p| ∂μ) ≤ τ := fun k hk => by
    have h := setIntegral_abs_le (μ := μ) (E := Sᶜ) (hU k) (hK k hk).1 hl
    have h1 : l * (∫ p, U k p ^ 2 ∂μ) ≤ l * K := mul_le_mul_of_nonneg_left (hK k hk).2 hl.le
    have h2 : μ.real Sᶜ / l ≤ ε / l := div_le_div_of_nonneg_right hSc hl.le
    exact h.trans (by rw [hτ]; linarith)
  -- the mean of U on the event
  have hon : ∀ k : ℕ, k ≤ m → (∫ p in S, U k p ∂μ) ≤ F + τ := fun k hk => by
    have h := integral_add_compl hSm (hU k)
    have h1 : -(∫ p in Sᶜ, U k p ∂μ) ≤ ∫ p in Sᶜ, |U k p| ∂μ := by
      rw [← integral_neg]
      exact setIntegral_mono (hU k).neg.integrableOn (hU k).abs.integrableOn
        fun p => neg_le_abs _
    linarith [hUmean k, hoff k hk]
  -- the start term vanishes
  have hstart := start_mean_zero (P := P) (σ := σ) hA hx hR hmean
  have hsx : (fun p : Ω × Profile ℝ => A.indicator (fun _ => (1:ℝ)) p.1 * p.2 (x p.1)) =
      S.indicator (fun p => p.2 (x p.1)) := by
    funext p; by_cases hp : p.1 ∈ A <;> simp [hS, hp, Set.indicator]
  rw [hsx] at hstart
  -- the cost term on the event
  have hDS : (∫ p in S, D p.1 ∂μ) ≤ Dbar := by
    have : S = A ×ˢ (univ : Set (Profile ℝ)) := by ext p; simp [hS]
    rw [this]
    have h := setIntegral_prod_mul (μ := P) (ν := σ) D (fun _ : Profile ℝ => (1:ℝ)) A univ
    simp only [mul_one, setIntegral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      smul_eq_mul] at h
    rw [h]; exact hDbar
  -- pointwise bound on the event
  have hpt : ∀ p ∈ S, (∑ k ∈ range m, |U ((k:ℤ)+1) p - U k p|) ≤
      U 0 p + U m p - 2 * p.2 (x p.1) + 4 * D p.1 := fun p hp => by
    obtain ⟨hn, h0, hmm, hl0, hlm⟩ := hgood p.1 hp
    have he := ends_variation (b := marks (M p.1)) (t := t) hn p.2 h0 hmm
    simp only [height] at hl0 hlm
    simp only [U, G, H, height]
    push_cast at he ⊢
    linarith
  -- assemble
  have hsumZ : ∀ p, (∑ k ∈ range m, |U ((k:ℤ)+1) p - U k p|) =
      ∑ k ∈ range m, |(G ((k:ℤ)+1) p - G k p) - (H ((k:ℤ)+1) p - H k p)| := fun p =>
    sum_congr rfl fun k _ => by simp only [U]; ring_nf
  have hint : ∀ k : ℤ, Integrable (fun p => |(G (k+1) p - G k p) - (H (k+1) p - H k p)|) μ :=
    fun k => (hZk k).abs
  have hint' : ∀ k : ℕ, Integrable
      (fun p => |(G ((k:ℤ)+1) p - G k p) - (H ((k:ℤ)+1) p - H k p)|) μ := fun k => hint k
  have hdU : ∀ k : ℕ, Integrable (fun p => |U ((k:ℤ)+1) p - U k p|) μ :=
    fun k => ((hU _).sub (hU _)).abs
  have htot : (m:ℝ) * ∫ p, |Z p| ∂μ =
      ∫ p, ∑ k ∈ range m, |U ((k:ℤ)+1) p - U k p| ∂μ := by
    simp only [hsumZ]
    rw [integral_finsetSum (range m) fun k _ => hint' k]
    rw [show (∫ p, |Z p| ∂μ) = ∫ p, |(G (0+1) p - G 0 p) - (H (0+1) p - H 0 p)| ∂μ from hstat i]
    rw [sum_congr rfl fun (k : ℕ) (_ : k ∈ range m) => hstat (k:ℤ), sum_const, card_range,
      nsmul_eq_mul]
  have hsumI : Integrable (fun p => ∑ k ∈ range m, |U ((k:ℤ)+1) p - U k p|) μ := by
    exact integrable_finsetSum (range m) fun k _ => hdU k
  have hsplit := integral_add_compl hSm hsumI
  -- off the event: each |ΔU| costs at most 2τ
  have hoffsum : (∫ p in Sᶜ, ∑ k ∈ range m, |U ((k:ℤ)+1) p - U k p| ∂μ) ≤ 2 * m * τ := by
    rw [integral_finsetSum (range m) fun k _ => (hdU k).integrableOn]
    have : ∀ k ∈ range m, (∫ p in Sᶜ, |U ((k:ℤ)+1) p - U k p| ∂μ) ≤ 2 * τ := by
      intro k hk
      have hk' := mem_range.mp hk
      have h1 := hoff (k+1) hk'
      have h2 := hoff k hk'.le
      push_cast at h1
      have h3 : (∫ p in Sᶜ, |U ((k:ℤ)+1) p - U k p| ∂μ) ≤
          ∫ p in Sᶜ, (|U ((k:ℤ)+1) p| + |U k p|) ∂μ :=
        setIntegral_mono ((hU _).sub (hU _)).abs.integrableOn
          ((hU _).abs.add (hU _).abs).integrableOn fun p => abs_sub _ _
      rw [integral_add (hU _).abs.integrableOn (hU _).abs.integrableOn] at h3
      linarith
    calc _ ≤ ∑ k ∈ range m, 2 * τ := sum_le_sum this
      _ = 2 * m * τ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  -- on the event
  have hU0 : (0:ℕ) ≤ m := Nat.zero_le m
  have honsum : (∫ p in S, ∑ k ∈ range m, |U ((k:ℤ)+1) p - U k p| ∂μ) ≤
      2 * (F + τ) + 4 * Dbar := by
    have hxS : IntegrableOn (fun p : Ω × Profile ℝ => p.2 (x p.1)) S μ :=
      (integrable_indicator_iff hSm).mp hstart.1
    have i0 : IntegrableOn (fun p => U 0 p) S μ := (hU 0).integrableOn
    have im : IntegrableOn (fun p => U m p) S μ := (hU m).integrableOn
    have ix : IntegrableOn (fun p => 2 * p.2 (x p.1)) S μ := hxS.const_mul 2
    have iD : IntegrableOn (fun p : Ω × Profile ℝ => 4 * D p.1) S μ :=
      ((hD.comp_fst σ).const_mul 4).integrableOn
    have i1 : IntegrableOn (fun p => U 0 p + U m p) S μ := i0.add im
    have i2 : IntegrableOn (fun p => U 0 p + U m p - 2 * p.2 (x p.1)) S μ := i1.sub ix
    have hR' : IntegrableOn (fun p => U 0 p + U m p - 2 * p.2 (x p.1) + 4 * D p.1) S μ :=
      i2.add iD
    have h1 := setIntegral_mono_on hsumI.integrableOn hR' hSm hpt
    have hxz : (∫ p in S, p.2 (x p.1) ∂μ) = 0 := by
      rw [← integral_indicator hSm]; exact hstart.2
    have e1 : (∫ p in S, (U 0 p + U m p - 2 * p.2 (x p.1) + 4 * D p.1) ∂μ) =
        (∫ p in S, U 0 p ∂μ) + (∫ p in S, U m p ∂μ) - 2 * (∫ p in S, p.2 (x p.1) ∂μ) +
          4 * ∫ p in S, D p.1 ∂μ := by
      rw [integral_add i2 iD, integral_sub i1 ix, integral_add i0 im,
        integral_const_mul, integral_const_mul]
    rw [e1, hxz] at h1
    have e0 := hon 0 hU0
    have em := hon m le_rfl
    push_cast at e0
    linarith

  have hfinal : (m:ℝ) * ∫ p, |Z p| ∂μ ≤ 2 * F + 4 * Dbar + (2 * m + 2) * τ := by
    rw [htot, ← hsplit]; linarith
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm1
  rw [le_div_iff₀ hmpos, mul_comm]
  exact hfinal

end TetrominoDeposition.Cell.TwoProfiles
