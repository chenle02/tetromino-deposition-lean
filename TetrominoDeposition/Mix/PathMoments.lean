/-
Le Chen. Proof of E:mix-42, `UniformMotionMoments`: every exponential
moment of the largest value with a price for the range, from E:mix-41 on m shorter intervals.
The sum over the sequences of bins is `PathBins.binWeight`.
-/
module

public import TetrominoDeposition.Mix.PathMotionTarget
public import TetrominoDeposition.Mix.PathBins
import TetrominoDeposition.Mix.PathMotionClosure
import TetrominoDeposition.Mix.PathChain
import TetrominoDeposition.Mix.PathCuts
import TetrominoDeposition.Cell.PhysicalModulusCuts
import TetrominoDeposition.Cell.PhysicalModulusCutLocate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix.PathMotion

open Ages Graphical Cell
open Ages (Diagram)
open Cell.PhysicalModulus
open PathBins

section Bins

variable {G : ℕ → ℤ → Counts × Marks → ℝ} {θ κ : ℝ}

/-- The sum reads only the first m records. -/
lemma binWeight_congr {R R' : ℕ → Counts × Marks} {m : ℕ} (h : ∀ i < m, R i = R' i) (k : ℤ) :
    binWeight G θ κ R m k = binWeight G θ κ R' m k := by
  unfold binWeight
  refine tsum_congr fun v => Finset.prod_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  rw [h (m-1-j) (by omega)]

/-- The sum over the bins -m, …, m of the start, as a function of the record of the interval. -/
def allBins (G : ℕ → ℤ → Counts × Marks → ℝ) (θ κ : ℝ) (v : ℕ → Time) (m : ℕ)
    (r : Counts × Marks) : ℝ≥0∞ :=
  ∑ k ∈ Finset.Icc (-(m:ℤ)) m,
    binWeight G θ κ (fun i => modSlab r.1 r.2 (v i) (v (i+1))) m k

lemma allBins_meas (hG : ∀ p k, Measurable (G p k)) (v : ℕ → Time) (m : ℕ) :
    Measurable (allBins G θ κ v m) :=
  Finset.measurable_sum _ fun _ _ => Measurable.tsum fun _ =>
    Finset.measurable_prod _ fun _ _ => (factor_meas hG _ _ _).comp (measurable_modSlab_pair _ _)

/-- A path that starts within A² of z starts in one of the bins -m, …, m of width b². -/
lemma start_bin {y z w W : ℝ} {m : ℕ} (hw : 0 < w) (hW : W ≤ m * w) (hy : |y - z| ≤ W) :
    binLabel z w y ∈ Finset.Icc (-(m:ℤ)) m := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 (hy.trans hW)
  rw [Finset.mem_Icc]
  constructor
  · refine Int.le_floor.2 ?_
    rw [le_div_iff₀ hw]
    push_cast
    linarith
  · have h := (Int.floor_le ((y - z) / w)).trans ((div_le_iff₀ hw).2 h₂)
    exact_mod_cast h

end Bins

section Point

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {ω : S}

lemma physical_real (u : Time) : X.physical ((X.α : ℝ) * u) = u := by
  rw [Diagram.physical, mul_div_cancel_left₀ _ X.pos.ne', Real.toNNReal_coe]

/-- **One path.** The value of a path of m pieces with a price for its range is at most the sum of
the variables of the pieces, less a price for every change of bin. -/
theorem path_moment {e z r b c T : ℝ} {m : ℕ} (he : 0 ≤ e) (hr : 0 < r) (hb : 0 < b) (hc : 0 < c)
    (hT : 0 ≤ T) (hTc : T ≤ c/2) (hm : 0 < m) {Z : ℕ → ℤ → ℝ}
    (hZ : ∀ (i : ℕ) (k : ℤ) (cs : List ℤ) (x y q : ℤ), pathOn X (e + i*r) r ω cs x y q →
      |(y:ℝ) - zLab z (b^2) k| ≤ b^2 → ∀ l ∈ Icc 0 r, ∀ (f : Bool) (p : ℤ),
        siteOn X (e + i*r) r ω cs x y q l f p → pathValue X r b q + c * (|(p:ℝ) - y| / b^2) ≤ Z i k)
    {cs : List ℤ} {x y q p : ℤ} {l : ℝ} {f : Bool} (hl : l ∈ Icc 0 (m*r))
    (hp : siteOn X e (m*r) ω cs x y q l f p) :
    ∃ L : ℕ → ℤ, L m = binLabel z (b^2) y ∧
      pathValue X (m*r) b q + T * (|(p:ℝ) - y| / b^2) ≤
        ∑ i ∈ Finset.range m, (Z i (L (i+1)) - c/2 * gapVal (L (i+1)) (L i)) := by
  have hw : 0 < b^2 := by positivity
  have hmr : 0 ≤ (m:ℝ) * r := by positivity
  let ts : ℕ → Time := fun i => X.physical (e + i*r)
  have hts : Monotone ts := fun i j hij => physical_mono X (by
    have : (i:ℝ) ≤ j := by exact_mod_cast hij
    have := mul_le_mul_of_nonneg_right this hr.le
    linarith)
  have hsucc (i : ℕ) : ts (i+1) = X.physical (e + i*r + r) := by
    simp only [ts]
    congr 1
    push_cast
    ring
  have h0 : ts 0 = X.physical e := by simp [ts]
  have hage (i : ℕ) : 0 ≤ e + i*r := by positivity
  -- an ordinary cut with the same site
  have hcut : ∃ u : Time, ts 0 ≤ u ∧ u ≤ ts m ∧
      modOrdCut (X.N ω) (marks (X.B ω)) (ts 0) (ts m) cs x y q u p := by
    unfold siteOn at hp
    rw [add_sub_assoc, X.physical_add he hmr, X.physical_add he (sub_nonneg.2 hl.2)] at hp
    obtain ⟨u, -, h₁, -, -, h₂⟩ := cut_near (Q := univ) (mem_univ _)
      (fun a b hab => (exists_between hab).imp fun c hc => ⟨mem_univ _, hc⟩)
      (physical_mono X (by linarith [hl.1])) hp one_pos
    have hm' : ts m = X.physical e + X.physical (m*r) := X.physical_add he hmr
    rw [h0, hm']
    exact ⟨_, le_self_add, add_le_add_right h₁ _, h₂⟩
  obtain ⟨u, hu₀, hum, hcut⟩ := hcut
  obtain ⟨w, k, hx, hy, hk, hch, j, hj, hj₁, hj₂, l₁, hl₁, hcj⟩ :=
    chain_cut hts m hm hu₀ hum hcut
  let L : ℕ → ℤ := fun i => binLabel z (b^2) (w i)
  refine ⟨L, by simp only [L, hy], ?_⟩
  let D : ℕ → ℝ := fun i => |(w i:ℝ) - w (i+1)|
  let E : ℕ → ℝ := fun i => if i = j then |(p:ℝ) - w (j+1)| else D i
  -- each piece pays for its displacement
  have hD (i : ℕ) (hi : i < m) : pathValue X r b (k i) + c * (D i / b^2) ≤ Z i (L (i+1)) := by
    obtain ⟨l', hl'⟩ := hch i hi
    rw [hsucc] at hl'
    refine hZ i (L (i+1)) l' (w i) (w (i+1)) (k i) hl' (binLabel_abs_le hw) r ⟨hr.le, le_rfl⟩ false
      (w i) ?_
    unfold siteOn
    rw [add_sub_cancel_right]
    exact modCutPos_left_of_route (physical_mono X (by linarith)) hl'
  -- the piece with the cut pays for the way to the cut
  have hE (i : ℕ) (hi : i < m) : pathValue X r b (k i) + c * (E i / b^2) ≤ Z i (L (i+1)) := by
    by_cases hij : i = j
    · subst hij
      simp only [E, ite_true]
      have hα := X.pos
      have h₁ : e + i*r ≤ X.α * u := by
        rw [← sticky_physical X (hage i)]
        exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hj₁) hα.le
      have h₂ : (X.α : ℝ) * u ≤ e + i*r + r := by
        rw [← sticky_physical X (add_nonneg (hage i) hr.le), ← hsucc]
        exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hj₂) hα.le
      rw [hsucc] at hl₁ hcj
      refine hZ i (L (i+1)) l₁ (w i) (w (i+1)) (k i) hl₁ (binLabel_abs_le hw)
        (e + i*r + r - X.α * u) ⟨by linarith, by linarith⟩ false p ?_
      unfold siteOn
      rw [sub_sub_cancel, physical_real]
      exact hcj
    · simp only [E, hij, ite_false]
      exact hD i hi
  have hE0 : 0 ≤ ∑ i ∈ Finset.range m, E i / b^2 := Finset.sum_nonneg fun i _ => by
    simp only [E, D]
    split_ifs <;> positivity
  have hpy : |(p:ℝ) - y| / b^2 ≤ ∑ i ∈ Finset.range m, E i / b^2 := by
    rw [← Finset.sum_div, ← hy]
    exact div_le_div_of_nonneg_right (cut_sum (fun i => (w i:ℝ)) p hj) hw.le
  have hg (i : ℕ) : gapVal (L (i+1)) (L i) ≤ D i / b^2 := by
    have h₁ := binLabel_spec (z := z) (y_pos := (w (i+1) : ℝ)) hw
    have h₂ := binLabel_spec (z := z) (y_pos := (w i : ℝ)) hw
    refine (gapVal_le_of_offsets hw h₁.1 h₁.2 h₂.1 h₂.2).trans_eq ?_
    rw [abs_sub_comm]
  rw [← hk, value_sum]
  calc _ ≤ ∑ i ∈ Finset.range m, pathValue X r b (k i) +
        c/2 * ∑ i ∈ Finset.range m, E i / b^2 := by
        have h₁ := mul_le_mul_of_nonneg_left hpy hT
        have h₂ := mul_le_mul_of_nonneg_right hTc hE0
        linarith
    _ = ∑ i ∈ Finset.range m, (pathValue X r b (k i) + c/2 * (E i / b^2)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ _ := Finset.sum_le_sum fun i hi => ?_
  have h₁ := hD i (Finset.mem_range.1 hi)
  have h₂ := hE i (Finset.mem_range.1 hi)
  have h₃ := mul_le_mul_of_nonneg_left (hg i) (half_pos hc).le
  linarith

end Point

/-- **E:mix-42.** -/
theorem uniform_moments.{v} (hS : UniformScale.{v}) (hR : UniformScaleRatio.{v})
    (hM : UniformMotion.{v}) : UniformMotionMoments.{v} := by
  obtain ⟨c₀, q₀, s₀, -, -, hs₀, hS⟩ := hS
  obtain ⟨a, s₁, ha, hs₁, hR⟩ := hR
  obtain ⟨a₁, c, F, σ, t₀, -, -, hc, hF, hσ, ht₀, hM⟩ := hM
  intro κ τ hκ hτ
  obtain ⟨m, hmM, hm1⟩ := ((((tendsto_rpow_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
      (max (4*κ/σ) (4*τ/c))).and (Filter.eventually_ge_atTop 1)).exists
  simp only [Function.comp_apply] at hmM
  have hm : 0 < m := hm1
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  set M : ℝ≥0∞ := ((Finset.Icc (-(m:ℤ)) m).card : ℝ≥0∞) *
    ENNReal.ofReal (growth c F σ) ^ m with hMd
  have hMt : M ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  set s := max t₀ (max s₀ s₁) with hs
  have hs1 : 1 ≤ s := ht₀.trans (le_max_left _ _)
  refine ⟨1 + M.toReal, m * s, by positivity, ?_, ?_⟩
  · have : (1:ℝ) ≤ m := by exact_mod_cast hm1
    nlinarith
  intro S _ X t A ht hA e z he
  have := X.prob
  -- the pieces
  obtain ⟨r, rfl⟩ : ∃ r, t = m * r := ⟨t / m, by field_simp⟩
  have hrs : s ≤ r := le_of_mul_le_mul_left ht hmR
  have hr0 : 0 < r := by linarith
  have hrt : r ≤ m * r := le_mul_of_one_le_left hr0.le (by exact_mod_cast hm1)
  obtain ⟨b, hb, -⟩ :=
    (hS S X r (((le_max_left _ _).trans (le_max_right _ _)).trans hrs)).1
  have hb0 : 0 < b := one_pos.trans_le hb.1
  have hA0 : 0 < A := one_pos.trans_le hA.1
  have hq := hR S X r (m*r) b A (((le_max_right _ _).trans (le_max_right _ _)).trans hrs) hrt hb hA
  rw [mul_div_cancel_right₀ _ hr0.ne'] at hq
  set β := b / A with hβ
  have hβ0 : 0 < β := by positivity
  have hβm : β * ((m:ℝ) ^ a) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left hq.1 hβ0.le
    rw [hβ, show b / A * (A / b) = 1 by field_simp, ← hβ] at h
    linarith
  have hβκ : κ * β ≤ σ/2 := by
    have h := (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hmM) hβ0.le).trans hβm
    rw [mul_div_assoc', div_le_iff₀ hσ] at h
    linarith
  have hβτ : τ * β ≤ c/2 := by
    have h := (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hmM) hβ0.le).trans hβm
    rw [mul_div_assoc', div_le_iff₀ hc] at h
    linarith
  have hAb : A^2 ≤ m * b^2 := by
    have h := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hb0).1 hq.2) 2
    rwa [mul_pow, Real.sq_sqrt hmR.le] at h
  -- one variable per piece and bin
  choose G hG hG0 hGt hGp using fun (i : ℕ) (k : ℤ) =>
    hM S X r b ((le_max_left _ _).trans hrs) hb (e + i*r) (zLab z (b^2) k) (by positivity)
  let v : ℕ → Time := gridT 0 (X.physical r)
  let ts : ℕ → Time := gridT (X.physical e) (X.physical r)
  have hv (i : ℕ) : v i = X.physical (i*r) := gridT_physical X hr0.le i
  have hts (i : ℕ) : ts i = X.physical e + v i := by simp only [ts, v, gridT, zero_add]
  have hts' (i : ℕ) : ts i = X.physical (e + i*r) := by
    rw [hts, hv, X.physical_add he (by positivity)]
  have hrec (i : ℕ) (ω : S) : pieces X.N X.B ts ω i = slabRecord X (e + i*r) r ω := by
    simp only [pieces, slabRecord, hts']
    rw [show e + ((i+1 : ℕ) : ℝ) * r = e + i*r + r by push_cast; ring]
  have hkg : 0 < σ/2 * (c/2) := by positivity
  let W : Counts × Marks → ℝ≥0∞ := allBins G (σ/2) (σ/2 * (c/2)) v m
  have hWm : Measurable W := allBins_meas hG v m
  -- on the good event the sum of the slab is the sum of the pieces
  have hgood : ∀ᵐ ω ∂X.law, W (slabRecord X e (m*r) ω) =
      ∑ k ∈ Finset.Icc (-(m:ℤ)) m,
        binWeight G (σ/2) (σ/2 * (c/2)) (pieces X.N X.B ts ω) m k := by
    filter_upwards [search_event X.clocks.1] with ω hω
    refine Finset.sum_congr rfl fun k _ => binWeight_congr (fun i hi => ?_) k
    simp only [slabRecord, pieces, hts]
    rw [X.physical_add he (by positivity), ← hv m]
    exact slab_slab (fun i => (hω.1.1 i).2.1) _ (gridT_mono _ _ i.le_succ) (gridT_mono _ _ hi)
  have hslab : Measurable (slabRecord X e (m*r)) := (measurable_modSlab_pair _ _).comp
    (X.clocks.1.1.prodMk (marks_meas.comp X.clocks.2.1))
  have hmean : ∫⁻ ω, W (slabRecord X e (m*r) ω) ∂X.law ≤ M := by
    rw [lintegral_congr_ae hgood,
      lintegral_finsetSum _ fun k _ => binWeight_meas X.clocks hG ts m k]
    refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_).trans_eq (nsmul_eq_mul _ _)
    refine binWeight_mean X.clocks hG (gridT_mono _ _) (gridT_succ _ _) hkg (fun p k => ?_) m k
    refine tail_exp_moment ((hG p k).comp (pieces_meas X.clocks ts p)) hF hσ (half_pos hσ)
      (half_lt_self hσ) fun h hh => ?_
    have hset : {ω | h < G p k (pieces X.N X.B ts ω p)} =
        {ω | h < G p k (slabRecord X (e + p*r) r ω)} := by simp only [hrec]
    exact (congrArg X.law.real hset).trans_le (hGt p k h (zero_le_one.trans hh))
  have hW₀ : Measurable fun ω => W (slabRecord X e (m*r) ω) := hWm.comp hslab
  have hfin := ae_lt_top hW₀ (hmean.trans_lt hMt.lt_top).ne
  have hexp (ω : S) : Real.exp (κ * (Real.log (1 + (W (slabRecord X e (m*r) ω)).toReal) / κ)) =
      1 + (W (slabRecord X e (m*r) ω)).toReal := by
    rw [mul_div_cancel₀ _ hκ.ne', Real.exp_log (by positivity)]
  have hint := integrable_toReal_of_lintegral_ne_top hW₀.aemeasurable (hmean.trans_lt hMt.lt_top).ne
  refine ⟨fun R => Real.log (1 + (W R).toReal) / κ,
    (Real.measurable_log.comp (hWm.ennreal_toReal.const_add 1)).div_const κ, ?_, ?_, ?_⟩
  · filter_upwards [hgood, hfin, ae_all_iff.2 fun i => ae_all_iff.2 (hGp i)] with
      ω hω hlt hp cs x y q hpath hy l hl f p hsite
    obtain ⟨L, hL, hbound⟩ := path_moment (T := τ * β) (Z := fun i k => G i k (slabRecord X
      (e + i*r) r ω)) he hr0 hb0 hc (by positivity) hβτ hm
      (fun i k cs x y q h₁ h₂ => (hp i k cs x y q h₁ h₂).1) hl hsite
    set B := ∑ i ∈ Finset.range m, (G i (L (i+1)) (slabRecord X (e + i*r) r ω) -
      c/2 * gapVal (L (i+1)) (L i)) with hB
    have hV : κ * (pathValue X (m*r) A q + τ * (|(p:ℝ) - y| / A^2)) =
        κ * β * (pathValue X (m*r) b q + τ * β * (|(p:ℝ) - y| / b^2)) := by
      simp only [pathValue, hβ]
      field_simp
    -- the exponential of the sum is one term of the sum over the bins
    have hterm : Real.exp (σ/2 * B) ≤ (W (slabRecord X e (m*r) ω)).toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hlt.ne, hω]
      refine le_trans ?_ (Finset.single_le_sum (f := fun k => binWeight G (σ/2) (σ/2 * (c/2))
        (pieces X.N X.B ts ω) m k) (fun _ _ => bot_le)
        (hL ▸ start_bin (y := (y:ℝ)) (z := z) (by positivity) hAb hy : L m ∈ _))
      refine le_trans (le_of_eq ?_) (le_binWeight (pieces X.N X.B ts ω) m L)
      rw [hB, Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hrec]
      ring
    rw [le_div_iff₀' hκ, hV]
    refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans ?_
    rw [Real.le_log_iff_exp_le (by positivity)]
    rcases le_total B 0 with h | h
    · refine (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)).trans ?_
      exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    · refine ((Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hβκ h)).trans hterm).trans ?_
      exact le_add_of_nonneg_left zero_le_one
  · simp only [hexp]
    exact (integrable_const 1).add hint
  · simp only [hexp]
    rw [integral_add (integrable_const 1) hint, integral_const, probReal_univ, one_smul,
      integral_toReal hW₀.aemeasurable hfin]
    exact add_le_add_right (ENNReal.toReal_mono hMt hmean) 1

end TetrominoDeposition.Mix.PathMotion
