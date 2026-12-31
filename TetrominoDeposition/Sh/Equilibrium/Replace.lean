/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium). On the same clocks, the line of the random
slope may replace the profile at cost o(t) in the mean height at zero. The two flows differ by
at most the largest difference of the starts within the search radius, which depends only on
the clocks and has mean O(t). Port of Speed/GainReplace at move reward one. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Equilibrium.Uniform
public import TetrominoDeposition.Speed.GainReplace

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Equilibrium

open Graphical Cell Speed Ages

universe u

/-- Two flows on the same clocks differ by at most the difference of the starts nearby. -/
lemma flow_near (hp : PathMaxima) {n : Counts} (hn : good n) (hd : exactDepth n)
    (h h' : Profile ℝ) (t : Time) (y : ℤ) {M : ℝ}
    (hM : ∀ x : ℤ, |x - y| ≤ (depthAt n t y : ℤ) → |h x - h' x| ≤ M) :
    |flowOf n h t y - flowOf n h' t y| ≤ M := by
  have hm := ((hp 1 (by simp)).2 n hn full).2 0 t zero_le y
  have one (f f' : Profile ℝ)
      (hf : ∀ x : ℤ, |x - y| ≤ (depthAt n t y : ℤ) → f x - f' x ≤ M) :
      flowOf n f t y - flowOf n f' t y ≤ M := by
    obtain ⟨x, v, cs, hv, e⟩ := (hm.2.2.2 f).1
    obtain ⟨⟨q, hroute⟩, hr⟩ := id hv
    obtain ⟨hs, hxy, -, -⟩ := ((route_bounds _ _ _ _ _ _ _ _ hroute).2.2 .output).2 full rfl
    have hlen : cs.length ≤ depthAt n t y := (hd .output {0} {-1,0,1} 0 t zero_le y cs.length).mp hs
    have h1 : f' x + v ≤ flowOf n f' t y := (hm.2.2.2 f').2 ⟨x, v, cs, hv, rfl⟩
    have h2 := hf x (hxy.trans (by exact_mod_cast hlen))
    have h3 : flowOf n f t y = f x + v := e
    linarith
  exact abs_sub_le_iff.2 ⟨one h h' fun x hx => (le_abs_self _).trans (hM x hx),
    one h' h fun x hx => (neg_sub (h x) (h' x) ▸ neg_le_abs _).trans (hM x hx)⟩

lemma spread_nonneg (a : ℝ) (m : ℕ) (p : Profile ℝ) : 0 ≤ spread a m p :=
  Real.iSup_nonneg fun _ => abs_nonneg _

lemma near_spread (a : ℝ) {m : ℕ} (p : Profile ℝ) {x : ℤ} (hx : |x| ≤ (m : ℤ)) :
    |p x - a * x| ≤ spread a m p :=
  le_ciSup (f := fun j : Finset.Icc (-(m:ℤ)) m => |p j - a * j|) (Set.finite_range _).bddAbove
    ⟨x, Finset.mem_Icc.2 (abs_le.1 hx)⟩

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ν : Measure (Profile ℝ)} [IsProbabilityMeasure ν]

/-- The line of the random slope replaces the profile at cost o(t). -/
theorem replace_small (hp : PathMaxima) (hc : Clocks P N) {A : Profile ℝ → ℝ}
    (hi : ∀ m, Integrable (fun p => spread (A p) m p) ν)
    (hl : Tendsto (fun m : ℕ => (∫ p, spread (A p) m p ∂ν) / m) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∫⁻ z, ENNReal.ofReal
      |flowOf (N z.2) z.1 k 0 - flowOf (N z.2) (line (A z.1)) k 0| ∂(ν.prod P) ≤
      ENNReal.ofReal (δ * k) := by
  set K : ℝ := 3 * Real.exp 1 with hK
  have hKp : 0 < K := by positivity
  set ε : ℝ := δ / (2 * K) with hε
  have hεp : 0 < ε := by positivity
  obtain ⟨C, hC0, hC⟩ := linear_bound
    (fun m => integral_nonneg fun p => spread_nonneg (A p) m p) hl hεp
  let F : ℕ → Profile ℝ → ℝ≥0∞ := fun m p => ENNReal.ofReal (spread (A p) m p)
  have hFm (m : ℕ) : AEMeasurable (F m) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hi m).aestronglyMeasurable.aemeasurable
  have hFb (m : ℕ) : ∫⁻ p, F m p ∂ν ≤ ENNReal.ofReal ε * m + ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi m)
      (Eventually.of_forall fun p => spread_nonneg _ _ _)]
    refine (ENNReal.ofReal_le_ofReal (hC m)).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) hC0, ENNReal.ofReal_mul hεp.le, ENNReal.ofReal_natCast]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C / δ)
  filter_upwards [eventually_ge_atTop N₀] with k hk
  have hD := depth_law hc (k : Time) 0
  let R : Ω → ℕ := fun ω => depthAt (N ω) k 0
  have hRa : AEMeasurable R P := hD.2.1
  let D := hRa.mk R
  have hDe : R =ᵐ[P] D := hRa.ae_eq_mk
  have hED : ∫⁻ ω, (D ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (K * k) := by
    rw [lintegral_congr_ae (hDe.symm.mono fun ω h => by
      simp only [h] : (fun ω => (D ω : ℝ≥0∞)) =ᵐ[P] fun ω => (R ω : ℝ≥0∞))]
    have hRi : Integrable (fun ω => (R ω : ℝ)) P := hD.2.2.1
    have h1 : ∫⁻ ω, (R ω : ℝ≥0∞) ∂P = ENNReal.ofReal (∫ ω, (R ω : ℝ) ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hRi
        (Eventually.of_forall fun ω => Nat.cast_nonneg _)]
      simp only [ENNReal.ofReal_natCast]
    rw [h1]
    refine ENNReal.ofReal_le_ofReal (hD.2.2.2.1.trans_eq ?_)
    simp only [hK, NNReal.coe_natCast]
    ring
  have hpt : ∀ᵐ z ∂(ν.prod P), ENNReal.ofReal
      |flowOf (N z.2) z.1 k 0 - flowOf (N z.2) (line (A z.1)) k 0| ≤ F (D z.2) z.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (search_event hc),
      Measure.quasiMeasurePreserving_snd.ae hDe] with z hg hz
    rw [← hz]
    exact ENNReal.ofReal_le_ofReal (flow_near hp hg.1 hg.2 _ _ _ 0 fun x hx =>
      near_spread (A z.1) z.1 (by simpa using hx))
  calc _ ≤ ∫⁻ z, F (D z.2) z.1 ∂(ν.prod P) := lintegral_mono_ae hpt
    _ ≤ ENNReal.ofReal ε * ∫⁻ ω, (D ω : ℝ≥0∞) ∂P + ENNReal.ofReal C :=
        lintegral_indep_index_le hRa.measurable_mk hFm hFb
    _ ≤ ENNReal.ofReal ε * ENNReal.ofReal (K * k) + ENNReal.ofReal C := by gcongr
    _ = ENNReal.ofReal (δ / 2 * k + C) := by
        rw [← ENNReal.ofReal_mul hεp.le, ← ENNReal.ofReal_add (by positivity) hC0]
        congr 1
        rw [hε]
        field_simp
    _ ≤ ENNReal.ofReal (δ * k) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 2 * C / δ < k := hN₀.trans_le (by exact_mod_cast hk)
        rw [div_lt_iff₀ hδ] at h1
        linarith

end TetrominoDeposition.Sh.Equilibrium
