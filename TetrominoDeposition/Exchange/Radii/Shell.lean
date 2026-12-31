/-
Le Chen. The shell test at the radii of E:tt-bulk, read in the coordinates of the two
cuts: its frequency, and its invariance under the exchange at every smaller radius. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Algebra
public import TetrominoDeposition.Exchange.Radii.Translate
public import TetrominoDeposition.Exchange.MatchTarget
public import TetrominoDeposition.Shells.Variables.Target
public import TetrominoDeposition.Shells.Variables.Representatives
public import TetrominoDeposition.Ordered.FamilyTarget

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Variables
open Cell (AxisZ Copies Horizon exchangeAt)
open Match (hole)

variable {C C' : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {μ : Measure Clock} {τ : Measure Cut}

/-- About any two cuts, a pair of clocks has the law of the pair itself. -/
theorem view_law [IsProbabilityMeasure μ] [IsProbabilityMeasure τ] (hC : Translates C)
    (hC' : Translates C') (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2))
    (h : ∀ a d, MeasurePreserving (C' a d) (μ.map Subtype.val) (μ.map Subtype.val)) :
    MeasurePreserving (view C A) (Ordered.jointLaw τ μ)
      ((μ.map Subtype.val).prod (μ.map Subtype.val)) := by
  have hv : MeasurePreserving (Subtype.val : Clock → AxisZ) μ (μ.map Subtype.val) :=
    ⟨measurable_subtypeVal, rfl⟩
  have m : Measurable (view C A) := by
    have c1 : Measurable fun z : Pairs => z.1.1 := measurable_fst.fst
    have c2 : Measurable fun z : Pairs => z.1.2 := measurable_fst.snd
    exact (hm.comp ((c1.fst.sub_const A).prodMk
      (c1.snd.prodMk (measurable_subtypeVal.comp measurable_snd.fst)))).prodMk
      (hm.comp ((c2.fst.sub_const A).prodMk
      (c2.snd.prodMk (measurable_subtypeVal.comp measurable_snd.snd))))
  have hs := (MeasurePreserving.id (τ.prod τ)).skew_product (g := fun o X => view C A (o,X)) m
    (ae_of_all _ fun o => ((hv.comp (shift_law hC hC' hm (o.1.1-A) o.1.2 (h _ _))).prod
      (hv.comp (shift_law hC hC' hm (o.2.1-A) o.2.2 (h _ _)))).map_eq)
  exact measurePreserving_snd.comp hs

/-- The radii of E:tt-bulk in decreasing order, as in the list of stops: the exponents
from (1-ρ/4) log₂ n down to (1-ρ/2) log₂ n. -/
def level (ρ n : ℝ) (i : Fin (Ordered.dyadicCount n ρ)) : ℕ :=
  ⌈(1-ρ/2) * Real.log n / Real.log 2⌉₊ + i.rev.val

lemma level_gap {ρ n : ℝ} {i j : Fin (Ordered.dyadicCount n ρ)} {b : ℕ}
    (h : i.val + b ≤ j.val) : level ρ n j + b ≤ level ρ n i := by
  have := i.isLt; have := j.isLt
  simp only [level, Fin.val_rev]; omega

/-- The shell tests fail about the two cuts at the i-th radius. -/
def shellAt (C : ℝ → ℤ → AxisZ → AxisZ) (A : ℝ) (U : Readers) (σ Z D ρ n : ℝ)
    (i : Fin (Ordered.dyadicCount n ρ)) : Set Pairs :=
  (view C A ⁻¹' good U σ Z D (level ρ n i))ᶜ

variable {U : Readers} {σ Z D ρ n : ℝ}

/-- The two counts of bad radii agree. -/
lemma excess_view :
    Ordered.excess (shellAt C A U σ Z D ρ n) =
      view C A ⁻¹' Variables.excess U σ Z D (1-ρ/2) (1-ρ/4) n (1/100) := by
  classical
  ext z
  have hc : (indices (1-ρ/2) (1-ρ/4) n).card = Ordered.dyadicCount n ρ := by
    simp [indices, Ordered.dyadicCount]
  have hf : Ordered.failures (shellAt C A U σ Z D ρ n) z =
      ((indices (1-ρ/2) (1-ρ/4) n).filter fun j => view C A z ∉ good U σ Z D j).card := by
    rw [Finset.card_filter, indices, Finset.sum_Ico_eq_sum_range, Finset.sum_range,
      ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [shellAt, level, mem_compl_iff, mem_preimage]
    rfl
  simp only [Ordered.excess, Variables.excess, mem_ofPred_eq, mem_preimage, hc, hf]
  rw [← @Nat.cast_lt ℝ]
  push_cast
  constructor <;> intro h <;> linarith

/-- The clause `frequency` of `Ordered.Shells`, for one law of the cuts at a time. -/
theorem shell_frequency [IsProbabilityMeasure μ] [IsProbabilityMeasure τ]
    {M : Measure Copies} (hv : MeasurePreserving (view C A) (Ordered.jointLaw τ μ) M) {η : ℝ}
    (hm : MeasurableSet (Variables.excess U σ Z D (1-ρ/2) (1-ρ/4) n (1/100)))
    (hb : M.real (Variables.excess U σ Z D (1-ρ/2) (1-ρ/4) n (1/100)) ≤ η) :
    (Ordered.jointLaw τ μ).real (Ordered.excess (shellAt C A U σ Z D ρ n)) ≤ η := by
  rw [excess_view, measureReal_def, hv.measure_preimage hm.nullMeasurableSet]
  exact hb

/-- The hole C_r is the cylinder of the shell estimates. -/
lemma hole_cylinder (S : Scales) (D : ℝ) (j : ℕ) :
    hole S (Variables.radius j) D 1 = Variables.cylinder S.B D j := by
  funext p
  simp [hole, Variables.cylinder, Scales.W]

/-- C_l lies in I_r once l ≤ h r. -/
lemma hole_le {S : Scales} {v : ℝ → ℝ} (phys : S.Physical v) (hD : 0 ≤ D) {l r h : ℝ}
    (hl : 0 < l) (hlr : l ≤ r) (h1 : l ≤ h*r) : hole S l D 1 ≤ hole S r D h := by
  intro p
  have hw : D * S.W l ≤ D * S.W r := mul_le_mul_of_nonneg_left (width_mono phys hl hlr) hD
  unfold hole
  by_cases hp : |(p.1 : ℝ)| ≤ D * S.W l
  · rw [ite_eq_left hp, ite_eq_left (hp.trans hw), one_mul]
    exact Real.toNNReal_le_toNNReal h1
  · rw [ite_eq_right hp]; exact zero_le

/-- The holes of two radii of the list, b steps apart, once 2^(-b) ≤ h. -/
lemma holes_nested {S : Scales} {v : ℝ → ℝ} (phys : S.Physical v) (hD : 0 ≤ D) {h : ℝ}
    {b : ℕ} (hb : 1 ≤ h * 2^b) {i j : Fin (Ordered.dyadicCount n ρ)}
    (hij : i.val + b ≤ j.val) :
    hole S (Variables.radius (level ρ n j)) D 1 ≤
      hole S (Variables.radius (level ρ n i)) D h := by
  have hg := level_gap (ρ := ρ) (n := n) hij
  have h2 : Variables.radius (level ρ n j) * 2^b ≤ Variables.radius (level ρ n i) := by
    simp only [Variables.radius, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hg
  have h3 : 0 < Variables.radius (level ρ n j) := by unfold Variables.radius; positivity
  have h4 : (0:ℝ) < 2^b := by positivity
  have h5 : 0 < h := by by_contra hh; nlinarith
  refine hole_le phys hD h3 ?_ ?_
  · nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := b)]
  · calc _ ≤ Variables.radius (level ρ n j) * (h * 2^b) := le_mul_of_one_le_right h3.le hb
      _ = h * (Variables.radius (level ρ n j) * 2^b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 h5.le

/-- The shell test at one radius is kept by the exchange at this and every smaller one. -/
lemma shell_swap {S : Scales} {M : Measure Copies} {G : Set Pairs}
    {swap : Horizon → Pairs → Pairs} {fill : Horizon → Pairs → Clock × Clock → Pairs}
    (op : Operations C A G swap fill) (hU : LocalTests S.B M U) (hD : 1 ≤ D) {l j : ℕ}
    (hl : l ≤ j) (z : Pairs) :
    view C A (swap (hole S (Variables.radius l) D 1) z) ∈ good U σ Z D j ↔
      view C A z ∈ good U σ Z D j := by
  rw [hole_cylinder]
  refine swap_test op (fun X => ?_) z
  simp only [good, test, mem_ofPred_eq, hU.invariant D hD _ j l hl X]

end TetrominoDeposition.Exchange.Radii
