/-
Le Chen. B09 label and bin gap helpers, geometric row sum bound for gap weights over Z, and
first-bin finite label set bounds for E:tt-bins.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

namespace PhysicalModulus

noncomputable def intNatSumEquiv : (ℕ ⊕ ℕ) ≃ ℤ where
  toFun s := match s with
    | Sum.inl n => (n : ℤ)
    | Sum.inr n => -((n : ℤ) + 1)
  invFun z := if 0 ≤ z then Sum.inl z.toNat else Sum.inr (-z - 1).toNat
  left_inv := by
    intro s
    cases s with
    | inl n =>
        change (if (0 : ℤ) ≤ (n : ℤ) then Sum.inl (n : ℤ).toNat
          else Sum.inr (-(n : ℤ) - 1).toNat) = Sum.inl n
        rw [ite_eq_left (by omega : (0 : ℤ) ≤ (n : ℤ))]
        congr 1
    | inr n =>
        change (if (0 : ℤ) ≤ -((n : ℤ) + 1) then Sum.inl (-((n : ℤ) + 1)).toNat
          else Sum.inr (-(-((n : ℤ) + 1)) - 1).toNat) = Sum.inr n
        rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1))]
        congr 1
        omega
  right_inv := by
    intro z
    change (match (if (0 : ℤ) ≤ z then Sum.inl z.toNat
      else Sum.inr (-z - 1).toNat) with
      | Sum.inl n => (n : ℤ)
      | Sum.inr n => -((n : ℤ) + 1)) = z
    split_ifs with h
    · dsimp only
      have hz' : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg h
      rw [hz']
    · dsimp only
      have hzpos : (0 : ℤ) ≤ -z - 1 := by omega
      have hz' : (((-z - 1).toNat : ℕ) : ℤ) = -z - 1 :=
        Int.toNat_of_nonneg hzpos
      rw [hz']
      ring

lemma tsum_int_split (f : ℤ → ℝ≥0∞) :
    (∑' z : ℤ, f z) = (∑' n : ℕ, f (n : ℤ)) + (∑' n : ℕ, f (-((n : ℤ) + 1))) := by
  have he := intNatSumEquiv.tsum_eq f
  have ht := Summable.tsum_sum (f := fun s : ℕ ⊕ ℕ => f (intNatSumEquiv s))
    CompleteLattice.summable CompleteLattice.summable
  rw [← he]
  exact ht

def gapVal (a b : ℤ) : ℝ := max (|(a : ℝ) - (b : ℝ)| - 1) 0

noncomputable def addIntEquiv (a : ℤ) : ℤ ≃ ℤ where
  toFun b := a + b
  invFun b := b - a
  left_inv := fun x => by ring
  right_inv := fun x => by ring

def gapW (κ : ℝ) (a b : ℤ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-κ * gapVal a b))

def rowGapB (κ : ℝ) : ℝ :=
  Real.exp κ * (1 - Real.exp (-κ))⁻¹ + Real.exp κ * (1 - Real.exp (-κ))⁻¹

lemma rowGapB_pos {κ : ℝ} (hκ : 0 < κ) : 0 < rowGapB κ := by
  have hlt : Real.exp (-κ) < 1 := by
    calc Real.exp (-κ) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  unfold rowGapB
  have hpos : 0 < Real.exp κ * (1 - Real.exp (-κ))⁻¹ :=
    mul_pos (Real.exp_pos _) (inv_pos.mpr (by linarith))
  linarith

lemma exp_pow_eq (κ : ℝ) (n : ℕ) :
    Real.exp (-κ * ((n : ℝ) - 1)) = Real.exp κ * (Real.exp (-κ)) ^ n := by
  have hpow : Real.exp ((n : ℝ) * (-κ)) = (Real.exp (-κ)) ^ n :=
    Real.exp_natCast_mul n (-κ)
  calc Real.exp (-κ * ((n : ℝ) - 1))
      = Real.exp (κ + (n : ℝ) * (-κ)) := congrArg Real.exp (by ring)
    _ = Real.exp κ * Real.exp ((n : ℝ) * (-κ)) := Real.exp_add _ _
    _ = Real.exp κ * (Real.exp (-κ)) ^ n :=
        congrArg (fun t : ℝ => Real.exp κ * t) hpow

lemma row_sum_le (κ : ℝ) (hκ : 0 < κ) (a : ℤ) :
    (∑' b : ℤ, gapW κ a b) ≤ ENNReal.ofReal (rowGapB κ) := by
  have hr0 : 0 < Real.exp (-κ) := Real.exp_pos _
  have hκ0 : 0 < Real.exp κ := Real.exp_pos _
  have hrlt : Real.exp (-κ) < 1 := by
    calc Real.exp (-κ) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hreindex : (∑' b : ℤ, gapW κ a b) =
      ∑' d : ℤ, gapW κ 0 d := by
    have he := (addIntEquiv a).tsum_eq (fun b => gapW κ a b)
    rw [← he]
    apply tsum_congr
    intro b
    have hgap : gapVal a (addIntEquiv a b) = gapVal 0 b := by
      unfold gapVal
      have hsub : (a : ℝ) - ((addIntEquiv a b : ℤ) : ℝ) =
          (0 : ℝ) - (b : ℝ) := by
        simp only [addIntEquiv, Equiv.coe_fn_mk]
        push_cast
        ring
      rw [hsub]
      simp
    unfold gapW
    rw [hgap]
  rw [hreindex, tsum_int_split]
  have hpos_term : ∀ n : ℕ, gapW κ 0 ((n : ℤ)) ≤
      ENNReal.ofReal (Real.exp κ * (Real.exp (-κ)) ^ n) := by
    intro n
    unfold gapW gapVal
    push_cast
    have habs : |(0 : ℝ) - (n : ℝ)| = (n : ℝ) := by
      rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
    rw [habs]
    have hge : ((n : ℝ) - 1) ≤ max ((n : ℝ) - 1) 0 := le_max_left _ _
    apply ENNReal.ofReal_le_ofReal
    rw [← exp_pow_eq]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hge hκ.le
    linarith
  have hneg_term : ∀ n : ℕ, gapW κ 0 (-((n : ℤ) + 1)) ≤
      ENNReal.ofReal (Real.exp κ * (Real.exp (-κ)) ^ n) := by
    intro n
    unfold gapW gapVal
    push_cast
    have habs : |(0 : ℝ) - (-((n : ℝ) + 1))| = (n : ℝ) + 1 := by
      rw [show (0 : ℝ) - (-((n : ℝ) + 1)) = (n : ℝ) + 1 by ring]
      exact abs_of_nonneg (by positivity)
    rw [habs]
    have hge : ((n : ℝ) - 1) ≤ max (((n : ℝ) + 1) - 1) 0 := by
      apply le_trans _ (le_max_left _ _)
      linarith
    apply ENNReal.ofReal_le_ofReal
    rw [← exp_pow_eq]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hge hκ.le
    linarith
  have htsum_nat : (∑' n : ℕ, ENNReal.ofReal (Real.exp κ * (Real.exp (-κ)) ^ n)) ≤
      ENNReal.ofReal (Real.exp κ * (1 - Real.exp (-κ))⁻¹) := by
    have hseq : ∀ n : ℕ, ENNReal.ofReal (Real.exp κ * (Real.exp (-κ)) ^ n) =
        ENNReal.ofReal (Real.exp κ) * (ENNReal.ofReal (Real.exp (-κ))) ^ n := by
      intro n
      rw [ENNReal.ofReal_mul hκ0.le, ENNReal.ofReal_pow hr0.le n]
    simp_rw [hseq]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsubE : (1 : ℝ≥0∞) - ENNReal.ofReal (Real.exp (-κ)) =
        ENNReal.ofReal (1 - Real.exp (-κ)) := by
      have h := ENNReal.ofReal_sub (1 : ℝ) hr0.le
      rw [ENNReal.ofReal_one] at h
      exact h.symm
    have hinvE : (1 - ENNReal.ofReal (Real.exp (-κ)))⁻¹ =
        ENNReal.ofReal ((1 - Real.exp (-κ))⁻¹) := by
      calc (1 - ENNReal.ofReal (Real.exp (-κ)))⁻¹
          = (ENNReal.ofReal (1 - Real.exp (-κ)))⁻¹ := congrArg (fun x : ℝ≥0∞ => x⁻¹) hsubE
        _ = ENNReal.ofReal ((1 - Real.exp (-κ))⁻¹) :=
            (ENNReal.ofReal_inv_of_pos (by linarith)).symm
    rw [hinvE]
    exact le_of_eq ((ENNReal.ofReal_mul hκ0.le).symm)
  have h1 := tsum_le_tsum (f := fun n : ℕ => gapW κ 0 ((n : ℤ)))
    (g := fun n => ENNReal.ofReal (Real.exp κ * (Real.exp (-κ)) ^ n))
    (fun n => hpos_term n)
  have h2 := tsum_le_tsum (f := fun n : ℕ => gapW κ 0 (-((n : ℤ) + 1)))
    (g := fun n => ENNReal.ofReal (Real.exp κ * (Real.exp (-κ)) ^ n))
    (fun n => hneg_term n)
  have hadd := add_le_add (le_trans h1 htsum_nat) (le_trans h2 htsum_nat)
  have hx0 : (0 : ℝ) ≤ Real.exp κ * (1 - Real.exp (-κ))⁻¹ :=
    (mul_pos hκ0 (inv_pos.mpr (by linarith))).le
  rw [← ENNReal.ofReal_add hx0 hx0] at hadd
  simpa only [rowGapB] using hadd

lemma lintegral_finset_sum_all {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      have hfun : (fun ω => ∑ i ∈ insert a s, f i ω) =
          fun ω => f a ω + ∑ i ∈ s, f i ω := by
        funext ω
        rw [Finset.sum_insert ha]
      rw [hfun, lintegral_add_left (hf a) _]
      rw [show (fun ω => ∑ i ∈ s, f i ω) = (fun ω => ∑ i ∈ s, f i ω) from rfl] at ih ⊢
      rw [ih]
      simp [Finset.sum_insert ha]

lemma gapVal_nonneg (a b : ℤ) : 0 ≤ gapVal a b := le_max_right _ _

def zLab (z Wp : ℝ) (k : ℤ) : ℝ := z + (k : ℝ) * Wp

noncomputable def binLabel (z Wp y_pos : ℝ) : ℤ :=
  ⌊(y_pos - z) / Wp⌋

lemma binLabel_spec {z Wp y_pos : ℝ} (hWp : 0 < Wp) :
    0 ≤ y_pos - zLab z Wp (binLabel z Wp y_pos) ∧
      y_pos - zLab z Wp (binLabel z Wp y_pos) < Wp := by
  have h1 := Int.floor_le ((y_pos - z) / Wp)
  have h2 := Int.lt_floor_add_one ((y_pos - z) / Wp)
  have hcast : (binLabel z Wp y_pos : ℝ) = (⌊(y_pos - z) / Wp⌋ : ℤ) := rfl
  have hm1 := mul_le_mul_of_nonneg_right h1 hWp.le
  have hm2 := mul_lt_mul_of_pos_right h2 hWp
  have hdiv1 : ((y_pos - z) / Wp) * Wp = y_pos - z :=
    div_mul_cancel₀ (y_pos - z) (ne_of_gt hWp)
  have hdiv2 : ((⌊(y_pos - z) / Wp⌋ : ℤ) + 1 : ℝ) * Wp =
      (⌊(y_pos - z) / Wp⌋ : ℤ) * Wp + Wp := by ring
  rw [hdiv1] at hm1
  rw [hdiv2] at hm2
  unfold zLab
  rw [hcast]
  constructor <;> linarith

lemma binLabel_abs_le {z Wp y_pos : ℝ} (hWp : 0 < Wp) :
    |y_pos - zLab z Wp (binLabel z Wp y_pos)| ≤ Wp := by
  obtain ⟨h1, h2⟩ := binLabel_spec (y_pos := y_pos) hWp
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

lemma gapVal_le_of_offsets {z Wp u v : ℝ} {a b : ℤ} (hWp : 0 < Wp)
    (ha1 : 0 ≤ u - zLab z Wp a) (ha2 : u - zLab z Wp a < Wp)
    (hb1 : 0 ≤ v - zLab z Wp b) (hb2 : v - zLab z Wp b < Wp) :
    gapVal a b ≤ |u - v| / Wp := by
  have hDk : ((a : ℝ) - (b : ℝ)) * Wp = (u - v) - ((u - zLab z Wp a) - (v - zLab z Wp b)) := by
    unfold zLab
    ring
  have huv : -( |u - v| ) ≤ u - v ∧ u - v ≤ |u - v| :=
    abs_le.mp (le_refl |u - v|)
  have hDk_abs : |((a : ℝ) - (b : ℝ)) * Wp| ≤ |u - v| + Wp := by
    rw [hDk, abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_of_pos hWp] at hDk_abs
  have hgap : |(a : ℝ) - (b : ℝ)| - 1 ≤ |u - v| / Wp := by
    apply (le_div_iff₀ hWp).mpr
    have hgoal : (|(a : ℝ) - (b : ℝ)| - 1) * Wp ≤ |u - v| := by
      linarith
    linarith
  exact max_le_iff.mpr ⟨hgap, div_nonneg (abs_nonneg _) hWp.le⟩

lemma expMomentBound_pos {Cz cz θ : ℝ} (hCz : 0 < Cz) (_hθ : 0 < θ) (hθcz : θ < cz) :
    0 < expMomentBound Cz cz θ := by
  unfold expMomentBound
  have h1 : 0 < Real.exp (2 * θ) := Real.exp_pos _
  have h2 : 0 < expStepC Cz cz θ := expStepC_pos hCz
  have h3 : 0 < (1 - expRate cz θ)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (expRate_lt_one hθcz))
  exact add_pos h1 (mul_pos h2 h3)

def firstN (W Wp : ℝ) : ℕ := ⌊W / Wp⌋₊ + 2

def firstLabelSet (W Wp : ℝ) : Finset ℤ :=
  Finset.Icc (-((firstN W Wp : ℕ) : ℤ)) ((firstN W Wp : ℕ) : ℤ)

lemma mem_firstLabelSet {W Wp : ℝ} (_hWp : 0 < Wp) {k : ℤ}
    (hk : |(k : ℝ)| ≤ W / Wp + 1) :
    k ∈ firstLabelSet W Wp := by
  have hfl := Nat.lt_floor_add_one (W / Wp)
  have hN : |(k : ℝ)| < ((firstN W Wp : ℕ) : ℝ) := by
    unfold firstN
    push_cast
    linarith
  rw [abs_lt] at hN
  have h1 : -((firstN W Wp : ℕ) : ℤ) < k := by exact_mod_cast hN.1
  have h2 : k < ((firstN W Wp : ℕ) : ℤ) := by exact_mod_cast hN.2
  exact Finset.mem_Icc.mpr ⟨le_of_lt h1, le_of_lt h2⟩

lemma firstLabelSet_card_le {W Wp : ℝ} (hW0 : 0 ≤ W) (hWp : 0 < Wp)
    {m : ℕ} (hm : 1 ≤ m) (hWm : W / Wp ≤ (m : ℝ)) :
    (firstLabelSet W Wp).card ≤ 7 * m := by
  have hfl : (⌊W / Wp⌋₊ : ℝ) ≤ W / Wp :=
    Nat.floor_le (div_nonneg hW0 hWp.le)
  have hnat : ⌊W / Wp⌋₊ ≤ m := by
    have hle : (⌊W / Wp⌋₊ : ℝ) ≤ (m : ℝ) := le_trans hfl hWm
    exact_mod_cast hle
  have hNle : firstN W Wp ≤ m + 2 := Nat.add_le_add_right hnat 2
  unfold firstLabelSet
  rw [Int.card_Icc]
  have heq : (((firstN W Wp : ℕ) : ℤ) + 1 - (-((firstN W Wp : ℕ) : ℤ))) =
      ((2 * firstN W Wp + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [heq, Int.toNat_natCast]
  omega

end PhysicalModulus

end TetrominoDeposition.Cell
