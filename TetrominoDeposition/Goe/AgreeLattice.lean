/-
Le Chen. T:goe-flat, step 4: the coupling on the lattice. The columns near the i-th
interval come from the i-th environment and all other columns from one more environment. Off a
small event the rewards near the i-th interval are those of the i-th environment. Book,
Chapter 18, L:goe-coupling.
-/
module

public import TetrominoDeposition.Goe.AgreeEvent
public import TetrominoDeposition.Goe.CandidateStrip

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace TetrominoDeposition.Goe

open Cell (AxisZ)
open Shells
open Graphical (Counts)

variable {α : unitInterval} {T : Type} [MeasurableSpace T] {μ : Measure T}
  [IsProbabilityMeasure μ] {N : T → Counts} {A : T → Cell.Bits} {l : ℕ}

/-! ### The columns -/

open scoped Classical in
/-- The environment of a column: the i-th one if the column lies in the i-th interval. -/
def columnOf (P : ℝ) (a b : Fin l → ℝ) (z : ℤ) : Option (Fin l) :=
  if H : ∃ i, (z : ℝ) / P ∈ Icc (a i) (b i) then some H.choose else none

lemma columnOf_eq {P : ℝ} {a b : Fin l → ℝ}
    (hd : Pairwise fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) {z : ℤ} {i : Fin l}
    (h : (z : ℝ) / P ∈ Icc (a i) (b i)) : columnOf P a b z = some i := by
  classical
  have H : ∃ i, (z : ℝ) / P ∈ Icc (a i) (b i) := ⟨i, h⟩
  rw [columnOf, dite_eq_left H]
  by_contra hne
  exact disjoint_left.1 (hd fun e => hne (congrArg some e)) H.choose_spec h

omit [MeasurableSpace T] in
/-- In a column of the environment o the glued environment has the launches of o. -/
lemma launch_glue {O : Type} {sel : ℤ → O} {o : O} {z : Cell.Tag} (h : sel z.1 = o)
    (w : (O → T) × (O → T)) (r : ℝ) :
    Launch (wholeAxis (glueCounts sel N) (glueBits sel A) w) r z ↔
      Launch (wholeAxis (fun e : O → T => N (e o)) (fun e => A (e o)) w) r z := by
  have key (e : O → T) (u : ℝ≥0) :
      Cell.stored (glueCounts sel N) (glueBits sel A) e (z.1, z.2) u =
        Cell.stored (fun e : O → T => N (e o)) (fun e => A (e o)) e (z.1, z.2) u := by
    simp only [Cell.stored, Function.comp, Cell.storeField, Cell.clocksOf, Cell.fieldOf,
      Cell.stream, Cell.splitAt, glueCounts, glueBits, h]
  unfold Launch Graphical.ring wholeAxis Prod.map
  split_ifs <;> simp only [key]

/-! ### The agreement -/

/-- The rewards at the scale n over the duration h, at the points x and y. -/
def rewardAt (X : AxisZ) (n h x y : ℝ) : ℝ :=
  cutReward X 0 (n * h) (scaledSite n x) (scaledSite n y)

lemma site_near {P z w δ : ℝ} (hP : 0 ≤ P) (h : |z - w| ≤ δ) :
    |((⌊P * z⌋ : ℤ) : ℝ) - (⌊P * w⌋ : ℤ)| ≤ P * δ + 1 := by
  have h1 := Int.floor_le (P * z)
  have h2 := Int.lt_floor_add_one (P * z)
  have h3 := Int.floor_le (P * w)
  have h4 := Int.lt_floor_add_one (P * w)
  obtain ⟨h5, h6⟩ := abs_le.1 h
  have h7 := mul_le_mul_of_nonneg_left h5 hP
  have h8 := mul_le_mul_of_nonneg_left h6 hP
  rw [abs_le]
  constructor <;> linarith

/-- **The coupling on the lattice.** -/
theorem lattice_agreement (hα : 0 < (α : ℝ)) {v : ℝ → ℝ} (hv : Mix.PhysicalSpeed.{0} α v)
    (hm : MarkedClocks α μ N A) {n : ℕ → ℝ} (hl : Tendsto n atTop atTop) :
    ∃ C c τ : ℝ, 0 < C ∧ 0 < c ∧ 0 < τ ∧ τ < 1 ∧ ∀ h M R : ℝ, 0 < h → 1 ≤ M → 1 ≤ R →
      ∀ (l : ℕ) (a b : Fin l → ℝ), l ≤ 3 → (∀ i, b i - a i ≤ M * h ^ (2 / 3 : ℝ)) →
      (Pairwise fun i j => Disjoint
        (Icc (a i - R * h ^ (2 / 3 : ℝ)) (b i + R * h ^ (2 / 3 : ℝ)))
        (Icc (a j - R * h ^ (2 / 3 : ℝ)) (b j + R * h ^ (2 / 3 : ℝ)))) →
      ∀ᶠ m in atTop, ∃ sel : ℤ → Option (Fin l),
        ((Measure.pi fun _ : Option (Fin l) => μ).prod (Measure.pi fun _ => μ))
          {w | ¬ ∀ i, ∀ x y : ℝ, a i - h ^ (2 / 3 : ℝ) ≤ y → y ≤ b i + h ^ (2 / 3 : ℝ) →
            |x - y| ≤ R ^ τ * h ^ (2 / 3 : ℝ) + h ^ (2 / 3 : ℝ) →
            rewardAt (wholeAxis (glueCounts sel N) (glueBits sel A) w) (n m) h x y =
              rewardAt (wholeAxis (fun e : Option (Fin l) → T => N (e (some i)))
                (fun e => A (e (some i))) w) (n m) h x y}
          ≤ ENNReal.ofReal (C * (M + 1) * Real.exp (-(c * R ^ c))) := by
  obtain ⟨C₀, D, q, hC₀, hD, prob⟩ := held_probability hα hv hm
  set τ : ℝ := 1 / (4 * (q + 1)) with hτ
  have τ0 : 0 < τ := by positivity
  have τ1 : τ < 1 := by
    rw [hτ, div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ q := q.cast_nonneg
    linarith
  set H : ℝ := D * 4 ^ q + 2 with hH
  have H0 : 0 < H := by positivity
  refine ⟨24 * C₀ + Real.exp (H ^ 2), τ, τ, by positivity, τ0, τ0, τ1, ?_⟩
  intro h M R hh hM hR l a b hl3 len disj
  set r := h ^ (2 / 3 : ℝ) with hr
  have r0 : 0 < r := Real.rpow_pos_of_pos hh _
  have R0 : 0 < R := one_pos.trans_le hR
  set s := R ^ τ with hs
  have s1 : 1 ≤ s := Real.one_le_rpow hR τ0.le
  have s0 : 0 < s := one_pos.trans_le s1
  rcases lt_or_ge R (H ^ 2) with small | large
  · -- the bound is at least one
    refine Eventually.of_forall fun m => ⟨fun _ => none, prob_le_one.trans ?_⟩
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : τ * s ≤ H ^ 2 := by
      have h2 : s ≤ R := by
        simpa using Real.rpow_le_rpow_of_exponent_le hR τ1.le
      nlinarith
    have h3 : 1 ≤ Real.exp (H ^ 2) * Real.exp (-(τ * s)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have h4 := Real.exp_pos (-(τ * s))
    have h5 : Real.exp (H ^ 2) ≤ (24 * C₀ + Real.exp (H ^ 2)) * (M + 1) := by
      have := Real.exp_pos (H ^ 2)
      nlinarith
    exact h3.trans (mul_le_mul_of_nonneg_right h5 h4.le)
  -- the width of the confinement
  have wide : D * (4 * s * s) ^ q + 2 ≤ R := by
    have h1 : (s * s) ^ q ≤ Real.sqrt R := by
      rw [Real.sqrt_eq_rpow, hs, ← Real.rpow_add R0, ← Real.rpow_mul_natCast R0.le]
      refine Real.rpow_le_rpow_of_exponent_le hR ?_
      rw [hτ, ← add_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ q := q.cast_nonneg
      linarith
    have h2 : H ≤ Real.sqrt R := Real.le_sqrt_of_sq_le large
    have h3 : 1 ≤ Real.sqrt R := Real.one_le_sqrt.2 hR
    have h4 : D * (4 * s * s) ^ q ≤ D * 4 ^ q * Real.sqrt R := by
      rw [mul_assoc 4, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    calc _ ≤ H * Real.sqrt R := by rw [hH]; linarith
      _ ≤ Real.sqrt R * Real.sqrt R := by gcongr
      _ = R := Real.mul_self_sqrt R0.le
  have nh : Tendsto (fun m => n m * h) atTop atTop := hl.atTop_mul_const hh
  have big : ∀ᶠ m in atTop, 1 ≤ root (n m * h) :=
    ((tendsto_rpow_atTop (by norm_num)).comp nh).eventually_ge_atTop 1
  filter_upwards [hl.eventually_gt_atTop 0, big,
    nh.eventually (prob (4 * s) s (by linarith) s1)] with m n0 g1 event
  set P := n m ^ (2 / 3 : ℝ) with hP
  have P0 : 0 < P := Real.rpow_pos_of_pos n0 _
  have Pr : root (n m * h) ^ 2 = P * r := by
    rw [← root_sq (by positivity), hP, hr, Real.mul_rpow n0.le hh.le]
  have Pr1 : 1 ≤ P * r := by rw [← Pr]; exact one_le_pow₀ g1
  rw [Pr] at event
  set sel := columnOf P (fun i => a i - R * r) (fun i => b i + R * r) with hsel
  refine ⟨sel, ?_⟩
  set ρ : Measure (Option (Fin l) → T) := Measure.pi fun _ => μ with hρ
  let G := ⌈M⌉₊ + 3
  let y₀ (p : Fin l × Fin G) : ℤ := scaledSite (n m) (a p.1 - r + p.2 * r)
  let I (p : Fin l × Fin G) : Set ℤ := siteWindow (y₀ p) (4 * s * (P * r))
  let J (p : Fin l × Fin G) : Set ℤ := siteWindow (y₀ p) (D * (4 * s * s) ^ q * (P * r))
  let X := wholeAxis (glueCounts sel N) (glueBits sel A)
  let Z (i : Fin l) := wholeAxis (fun e : Option (Fin l) → T => N (e (some i)))
    (fun e => A (e (some i)))
  let B (p : Fin l × Fin G) : Set ((Option (Fin l) → T) × (Option (Fin l) → T)) :=
    {w | ¬ AllHeld (n m * h) (I p) (J p) (X w)} ∪ {w | ¬ AllHeld (n m * h) (I p) (J p) (Z p.1 w)}
  have hB (p) : (ρ.prod ρ) (B p) ≤ ENNReal.ofReal (2 * (C₀ * Real.exp (-s))) := by
    refine (measure_union_le _ _).trans ?_
    rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (event (y₀ p) _ ρ _ _ (marked_glue hm sel))
      (event (y₀ p) _ ρ _ _ (marked_eval hm _))
  refine (measure_mono (t := ⋃ p, B p) ?_).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun p _ => hB p).trans ?_))
  · intro w hw
    by_contra hn
    refine hw fun i x y hy1 hy2 hxy => ?_
    -- the centre below y
    have t0 : 0 ≤ (y - (a i - r)) / r := div_nonneg (by linarith) r0.le
    let g := ⌊(y - (a i - r)) / r⌋₊
    have f1 : (g : ℝ) * r ≤ y - (a i - r) := (le_div_iff₀ r0).1 (Nat.floor_le t0)
    have f2 : y - (a i - r) < (g + 1 : ℝ) * r := (div_lt_iff₀ r0).1 (Nat.lt_floor_add_one _)
    have f3 : g < G := by
      refine (Nat.floor_lt t0).2 ((div_lt_iff₀ r0).2 ?_)
      have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
      have h2 := mul_le_mul_of_nonneg_right h1 r0.le
      have h3 := len i
      simp only [G]
      push_cast
      linarith
    let p : Fin l × Fin G := (i, ⟨g, f3⟩)
    have hc : y₀ p = ⌊P * (a i - r + g * r)⌋ := rfl
    have hp : w ∉ B p := fun h => hn (mem_iUnion.2 ⟨p, h⟩)
    obtain ⟨hX, hZ⟩ := not_or.1 hp
    have hX := not_not.1 hX
    have hZ := not_not.1 hZ
    have ys : scaledSite (n m) y ∈ I p := by
      change |((⌊P * y⌋ : ℤ) : ℝ) - (y₀ p : ℤ)| ≤ _
      rw [hc]
      refine (site_near P0.le (δ := r) ?_).trans ?_
      · rw [abs_le]; constructor <;> linarith
      · nlinarith
    have xs : scaledSite (n m) x ∈ I p := by
      change |((⌊P * x⌋ : ℤ) : ℝ) - (y₀ p : ℤ)| ≤ _
      rw [hc]
      refine (site_near P0.le (δ := s * r + 2 * r) ?_).trans ?_
      · obtain ⟨h1, h2⟩ := abs_le.1 hxy
        rw [abs_le]; constructor <;> linarith
      · have := mul_le_mul_of_nonneg_right s1 (show 0 ≤ P * r by positivity)
        nlinarith
    refine held_agree (J := J p) (fun q' z hz => launch_glue ?_ w q') (hX _ _ xs ys) (hZ _ _ xs ys)
    -- the sites in J belong to the i-th environment
    refine columnOf_eq disj ?_
    have h1 : |(z.1 : ℝ) - (y₀ p : ℤ)| ≤ D * (4 * s * s) ^ q * (P * r) := hz
    rw [hc] at h1
    have h2 := Int.floor_le (P * (a i - r + g * r))
    have h3 := Int.lt_floor_add_one (P * (a i - r + g * r))
    have h4 := mul_le_mul_of_nonneg_right wide (show 0 ≤ P * r by positivity)
    obtain ⟨h5, h6⟩ := abs_le.1 h1
    have h7 : 0 ≤ P * (g * r) := by positivity
    have h8 := mul_le_mul_of_nonneg_left f1 P0.le
    have h9 := mul_le_mul_of_nonneg_left hy2 P0.le
    constructor
    · rw [le_div_iff₀ P0]; linarith
    · rw [div_le_iff₀ P0]; linarith
  · rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ((Finset.univ : Finset (Fin l × Fin G)).card : ℝ) ≤ 3 * (4 * (M + 1)) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have h2 := Nat.ceil_lt_add_one (zero_le_one.trans hM)
      have h3 : (l : ℝ) ≤ 3 := by exact_mod_cast hl3
      simp only [G]
      push_cast
      exact mul_le_mul h3 (by linarith) (by positivity) (by norm_num)
    have h2 : Real.exp (-s) ≤ Real.exp (-(τ * s)) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc _ ≤ 3 * (4 * (M + 1)) * (2 * (C₀ * Real.exp (-(τ * s)))) := by gcongr
      _ = 24 * C₀ * (M + 1) * Real.exp (-(τ * s)) := by ring
      _ ≤ _ := by
        have := Real.exp_pos (H ^ 2)
        gcongr
        linarith

end TetrominoDeposition.Goe
