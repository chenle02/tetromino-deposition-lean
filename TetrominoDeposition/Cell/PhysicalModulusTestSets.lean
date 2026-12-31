/-
Le Chen. B09 dyadic cell and bin test record sets with linear log thresholds, summable
failure-cost bounds over bin indices, and measurable bad-union set.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusPart
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalModulus

def binK (b : Bool) (n : ℕ) : ℤ :=
  if b then (n : ℤ) else -((n : ℤ) + 1)

def binAbs (b : Bool) (n : ℕ) : ℝ :=
  if b then (n : ℝ) else (n : ℝ) + 1

lemma binAbs_nonneg (b : Bool) (n : ℕ) : 0 ≤ binAbs b n := by
  cases b with
  | false =>
      change (0 : ℝ) ≤ (n : ℝ) + 1
      have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
  | true =>
      change (0 : ℝ) ≤ (n : ℝ)
      exact Nat.cast_nonneg n

lemma binK_cast_abs (b : Bool) (n : ℕ) : |((binK b n : ℤ) : ℝ)| = binAbs b n := by
  cases b with
  | false =>
      dsimp only [binK, binAbs]
      push_cast
      rw [abs_neg, abs_of_nonneg (by
        have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith)]
  | true =>
      dsimp only [binK, binAbs]
      push_cast
      exact abs_of_nonneg (Nat.cast_nonneg n)

/-- Dimensionless penalty threshold C₀ * (A + j + log(2 + binAbs * r)). -/
def penParam (C₀ A : ℝ) (j : ℕ) (b : Bool) (n : ℕ) (r : ℝ) : ℝ :=
  C₀ * (A + (j : ℝ) + Real.log (2 + binAbs b n * r))

lemma log_arg_ge_two (b : Bool) (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) :
    2 ≤ 2 + binAbs b n * r := by
  have hmul := mul_nonneg (binAbs_nonneg b n) hr0
  linarith

lemma penParam_ge_one {C₀ A r : ℝ} (hC₀ : 1 ≤ C₀) (hA : 1 ≤ A) (hr0 : 0 ≤ r)
    (j : ℕ) (b : Bool) (n : ℕ) : 1 ≤ penParam C₀ A j b n r := by
  have hu2 := log_arg_ge_two b n hr0
  have hlog : 0 ≤ Real.log (2 + binAbs b n * r) := Real.log_nonneg (by linarith)
  have hC₀0 : 0 < C₀ := by linarith
  have hbr : 1 ≤ A + (j : ℝ) + Real.log (2 + binAbs b n * r) := by
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hmul := mul_le_mul hC₀ hbr (by norm_num : (0 : ℝ) ≤ 1) hC₀0.le
  unfold penParam
  linarith

/-- Relative slab start time of dyadic cell (j, m). -/
def relStart (D : Time) (j m : ℕ) : Time := (m : Time) * dyLen D j

lemma relStart_add_le {D : Time} {j m : ℕ} (hm : m < 2 ^ j) :
    relStart D j m + dyLen D j ≤ D := by
  have hrel_eq : relStart D j m + dyLen D j =
      ((m + 1 : ℕ) : Time) * dyLen D j := by
    unfold relStart
    push_cast
    ring
  rw [hrel_eq]
  have hmcast : ((m + 1 : ℕ) : Time) ≤ ((2 : Time) ^ j) := by
    have hm' : ((m + 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ j) := by
      have h1 : (m + 1 : ℕ) ≤ 2 ^ j := by omega
      have h2 : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2 ⊢
      linarith
    exact_mod_cast hm'
  have hmul : ((m + 1 : ℕ) : Time) * dyLen D j ≤ ((2 : Time) ^ j) * dyLen D j :=
    mul_le_mul_of_nonneg_right hmcast bot_le
  rw [dyLen_mul_pow] at hmul
  exact hmul

lemma w_add_relStart_eq_gStart (w D : Time) (j m : ℕ) :
    w + relStart D j m = gStart w D j m := rfl

lemma gEnd_eq_w_add_relStart_add (w D : Time) (j m : ℕ) :
    gEnd w D j m = w + (relStart D j m + dyLen D j) := by
  rw [gEnd_eq_start_add]
  exact add_assoc w (relStart D j m) (dyLen D j)

/-- Squared scale W_L at piece cell length L_j. -/
def cellW (B : ℝ → ℝ) (D : Time) (j : ℕ) : ℝ := (B (dyLen D j : ℝ)) ^ 2

/-- Squared total scale W = B(D)^2. -/
def modW (B : ℝ → ℝ) (D : Time) : ℝ := (B (D : ℝ)) ^ 2

def cellRatio (B : ℝ → ℝ) (D : Time) (j : ℕ) : ℝ :=
  cellW B D j / modW B D

lemma cellW_pos {B : ℝ → ℝ} (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (D : Time) (j : ℕ)
    (hL : 0 < (dyLen D j : ℝ)) : 0 < cellW B D j :=
  pow_pos (hpos _ hL) 2

lemma modW_pos {B : ℝ → ℝ} (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (D : Time)
    (hD : 0 < (D : ℝ)) : 0 < modW B D :=
  pow_pos (hpos _ hD) 2

lemma cellW_le_modW {B : ℝ → ℝ} (hmono : MonotoneOn B (Ioi 0))
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (D : Time) (j : ℕ)
    (hL : 0 < (dyLen D j : ℝ)) (hLD : (dyLen D j : ℝ) ≤ (D : ℝ)) :
    cellW B D j ≤ modW B D := by
  have hD : 0 < (D : ℝ) := lt_of_lt_of_le hL hLD
  have hBle : B (dyLen D j : ℝ) ≤ B (D : ℝ) :=
    hmono (Set.mem_Ioi.mpr hL) (Set.mem_Ioi.mpr hD) hLD
  exact pow_le_pow_left₀ (hpos _ hL).le hBle 2

lemma cellRatio_pos {B : ℝ → ℝ} (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (D : Time) (j : ℕ)
    (hL : 0 < (dyLen D j : ℝ)) (hD : 0 < (D : ℝ)) : 0 < cellRatio B D j :=
  div_pos (cellW_pos hpos D j hL) (modW_pos hpos D hD)

lemma cellRatio_le_one {B : ℝ → ℝ} (hmono : MonotoneOn B (Ioi 0))
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (D : Time) (j : ℕ)
    (hL : 0 < (dyLen D j : ℝ)) (hLD : (dyLen D j : ℝ) ≤ (D : ℝ)) :
    cellRatio B D j ≤ 1 := by
  have hWpos := modW_pos hpos D (lt_of_lt_of_le hL hLD)
  have hle := cellW_le_modW hmono hpos D j hL hLD
  apply (div_le_iff₀ hWpos).mpr
  linarith

lemma cellRatio_inv_le {B : ℝ → ℝ} (hpos : ∀ t : ℝ, 0 < t → 0 < B t)
    (hsqrt : ∀ s t : ℝ, 0 < s → s ≤ t → B t / B s ≤ Real.sqrt (t / s)) (D : Time) (j : ℕ)
    (hL : 0 < (dyLen D j : ℝ)) (hLD : (dyLen D j : ℝ) ≤ (D : ℝ)) :
    (cellRatio B D j)⁻¹ ≤ (D : ℝ) / (dyLen D j : ℝ) := by
  have hinv : (cellRatio B D j)⁻¹ = modW B D / cellW B D j := by
    unfold cellRatio
    rw [inv_div]
  rw [hinv]
  exact b_sq_ratio_le hpos hsqrt hL hLD

lemma dyLen_le_D_real {D : Time} {j : ℕ} (hD : 0 < (D : ℝ)) :
    (dyLen D j : ℝ) ≤ (D : ℝ) := by
  rw [dyLen_coe]
  apply div_le_self hD.le
  exact_mod_cast (Nat.one_le_pow j 2 (by norm_num : (0 : ℕ) < 2))

def penAt (C₀ A : ℝ) (B : ℝ → ℝ) (D : Time) (j : ℕ) (b : Bool) (n : ℕ) : ℝ :=
  penParam C₀ A j b n (cellRatio B D j)

/-- Slab record good set for cell (j, m), bin branch (b, n), threshold A. -/
def cellGood (C₀ A : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (j m : ℕ)
    (b : Bool) (n : ℕ) : Set (Counts × Marks) :=
  penGoodRec v0 (B (dyLen D j : ℝ)) (penAt C₀ A B D j b n)
    (z + (binK b n : ℝ) * cellW B D j)
    (relStart D j m) (relStart D j m + dyLen D j)

lemma measurableSet_cellGood (C₀ A : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time)
    (j m : ℕ) (b : Bool) (n : ℕ) :
    MeasurableSet (cellGood C₀ A v0 B z D j m b n) :=
  measurableSet_penGoodRec _ _ _ _ _ _

/-- Failure cost majorant for one bin: constant times shifted reciprocal square. -/
def binCost (C_pen c_pen C₀ r A : ℝ) (j : ℕ) (n : ℕ) : ℝ :=
  (C_pen * Real.exp (-((c_pen * C₀) * (A + (j : ℝ))))) *
    ((1 + ((n : ℝ) + 1) * r)⁻¹) ^ 2

lemma binCost_nonneg {C_pen r A : ℝ} {c_pen C₀ : ℝ} (hCp : 0 ≤ C_pen) (hr : 0 < r)
    (j : ℕ) (n : ℕ) : 0 ≤ binCost C_pen c_pen C₀ r A j n := by
  unfold binCost
  apply mul_nonneg (mul_nonneg hCp (Real.exp_pos _).le)
  apply pow_nonneg
  apply inv_nonneg.mpr
  have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact add_nonneg (by norm_num) (mul_nonneg (by linarith) hr.le)

lemma exp_neg_two_log {u : ℝ} (hu : 0 < u) :
    Real.exp (-(2 * Real.log u)) = (u⁻¹) ^ 2 := by
  calc Real.exp (-(2 * Real.log u))
      = Real.exp (-Real.log u + -Real.log u) := by congr 1; ring
    _ = Real.exp (-Real.log u) * Real.exp (-Real.log u) := Real.exp_add _ _
    _ = (u⁻¹) ^ 2 := by rw [Real.exp_neg, Real.exp_log hu, pow_two]

lemma binCost_summable (C_pen c_pen C₀ r A : ℝ) (j : ℕ) (hr : 0 < r) :
    Summable (fun n : ℕ => binCost C_pen c_pen C₀ r A j n) := by
  have hs := (recipSq_shift_summable 1 r (by norm_num : (0 : ℝ) < 1) hr).mul_left
    (C_pen * Real.exp (-((c_pen * C₀) * (A + (j : ℝ)))))
  simpa only [binCost] using hs

lemma binCost_tsum_le {C_pen c_pen C₀ r A : ℝ} (hCp : 0 ≤ C_pen) (hr : 0 < r)
    (j : ℕ) :
    (∑' n : ℕ, binCost C_pen c_pen C₀ r A j n) ≤
      (C_pen * Real.exp (-((c_pen * C₀) * (A + (j : ℝ))))) * r⁻¹ := by
  have h1 : (∑' n : ℕ, binCost C_pen c_pen C₀ r A j n) =
      (C_pen * Real.exp (-((c_pen * C₀) * (A + (j : ℝ))))) *
        (∑' n : ℕ, ((1 + ((n : ℝ) + 1) * r)⁻¹) ^ 2) := by
    simp only [binCost]
    exact tsum_mul_left
  have hts := recipSq_shift_tsum_le (c := (1 : ℝ)) (r := r)
    (by norm_num : (0 : ℝ) < 1) hr
  rw [inv_one, mul_one] at hts
  rw [h1]
  exact mul_le_mul_of_nonneg_left hts (mul_nonneg hCp (Real.exp_pos _).le)

lemma exp_binCost_bound {C_pen c_pen C₀ r A : ℝ} (hCp : 0 ≤ C_pen)
    (hKe : 2 ≤ c_pen * C₀) (hr : 0 < r) (hr1 : r ≤ 1)
    (j : ℕ) (b : Bool) (n : ℕ) :
    C_pen * Real.exp (-(c_pen * penParam C₀ A j b n r)) ≤
      binCost C_pen c_pen C₀ r A j n := by
  obtain ⟨u, hu_def⟩ : ∃ x : ℝ, x = 2 + binAbs b n * r := ⟨_, rfl⟩
  have hu2 : 2 ≤ u := by rw [hu_def]; exact log_arg_ge_two b n hr.le
  have hu_pos : 0 < u := by linarith
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hexp_u : Real.exp (-((c_pen * C₀) * Real.log u)) ≤ (u⁻¹) ^ 2 := by
    have hmul : 2 * Real.log u ≤ (c_pen * C₀) * Real.log u :=
      mul_le_mul_of_nonneg_right hKe hlogu
    have hneg : -((c_pen * C₀) * Real.log u) ≤ -(2 * Real.log u) := by linarith
    exact le_of_le_of_eq (Real.exp_le_exp.mpr hneg) (exp_neg_two_log hu_pos)
  have hle_base : 1 + ((n : ℝ) + 1) * r ≤ u := by
    rw [hu_def]
    cases b with
    | false =>
        change 1 + ((n : ℝ) + 1) * r ≤ 2 + ((n : ℝ) + 1) * r
        linarith
    | true =>
        change 1 + ((n : ℝ) + 1) * r ≤ 2 + (n : ℝ) * r
        linarith
  have hx1pos : 0 < 1 + ((n : ℝ) + 1) * r := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hx : 0 < ((n : ℝ) + 1) * r := mul_pos (by linarith) hr
    linarith
  have hinv := inv_anti₀ hx1pos hle_base
  have hbase_sq : ((u⁻¹) ^ 2) ≤ ((1 + ((n : ℝ) + 1) * r)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hu_pos.le) hinv 2
  have hpen_arg : c_pen * penParam C₀ A j b n r =
      (c_pen * C₀) * (A + (j : ℝ)) + (c_pen * C₀) * Real.log u := by
    unfold penParam
    rw [← hu_def]
    ring
  have hexp_eq : Real.exp (-(c_pen * penParam C₀ A j b n r)) =
      Real.exp (-((c_pen * C₀) * (A + (j : ℝ)))) *
        Real.exp (-((c_pen * C₀) * Real.log u)) := by
    rw [← Real.exp_add]
    apply congrArg Real.exp
    rw [hpen_arg]
    ring
  calc C_pen * Real.exp (-(c_pen * penParam C₀ A j b n r))
      = (C_pen * Real.exp (-((c_pen * C₀) * (A + (j : ℝ))))) *
          Real.exp (-((c_pen * C₀) * Real.log u)) := by rw [hexp_eq]; ring
    _ ≤ (C_pen * Real.exp (-((c_pen * C₀) * (A + (j : ℝ))))) * ((u⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left hexp_u (mul_nonneg hCp (Real.exp_pos _).le)
    _ ≤ binCost C_pen c_pen C₀ r A j n := by
        unfold binCost
        exact mul_le_mul_of_nonneg_left hbase_sq (mul_nonneg hCp (Real.exp_pos _).le)

/-- Bad record set: union over levels j <= J, cells m < 2^j, and bin offsets n of
union of complements of the two branch good sets. -/
def badRec (C₀ A : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ) :
    Set (Counts × Marks) :=
  ⋃ (j : ℕ), ⋃ (_ : j ∈ Finset.range (J + 1)), ⋃ (m : ℕ),
    ⋃ (_ : m ∈ Finset.range (2 ^ j)), ⋃ (n : ℕ),
      (cellGood C₀ A v0 B z D j m true n)ᶜ ∪ (cellGood C₀ A v0 B z D j m false n)ᶜ

lemma measurableSet_badRec (C₀ A : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time)
    (J : ℕ) : MeasurableSet (badRec C₀ A v0 B z D J) := by
  apply Finset.measurableSet_biUnion
  intro j hj
  apply Finset.measurableSet_biUnion
  intro m hm
  apply MeasurableSet.iUnion
  intro n
  exact (measurableSet_cellGood C₀ A v0 B z D j m true n).compl.union
    (measurableSet_cellGood C₀ A v0 B z D j m false n).compl

lemma slab_cellGood_bad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) {v0 t₀ C_pen c_pen : ℝ} {B : ℝ → ℝ}
    (hIP : IntervalPenalty P N M v0 B t₀ C_pen c_pen)
    (w D : Time) (C₀ A z : ℝ) (j m : ℕ) (hm : m < 2 ^ j) (b : Bool) (n : ℕ)
    (hBpos : 0 < B (dyLen D j : ℝ)) (htL : t₀ ≤ (dyLen D j : ℝ))
    (hpen1 : 1 ≤ penAt C₀ A B D j b n) :
    P.real {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
        (cellGood C₀ A v0 B z D j m b n)ᶜ} ≤
      C_pen * Real.exp (-(c_pen * penAt C₀ A B D j b n)) := by
  have hcell : cellGood C₀ A v0 B z D j m b n =
      penGoodRec v0 (B (dyLen D j : ℝ)) (penAt C₀ A B D j b n)
        (z + (binK b n : ℝ) * cellW B D j)
        (relStart D j m) (relStart D j m + dyLen D j) := rfl
  rw [hcell]
  have hmeas : MeasurableSet {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
      penGoodRec v0 (B (dyLen D j : ℝ)) (penAt C₀ A B D j b n)
        (z + (binK b n : ℝ) * cellW B D j)
        (relStart D j m) (relStart D j m + dyLen D j)} :=
    measurableSet_slab_preimage hM w (w + D) (measurableSet_penGoodRec _ _ _ _ _ _)
  have hlow := slab_penGood_prob_ge hM hIP w D (relStart D j m) (dyLen D j)
    (relStart_add_le hm) (z + (binK b n : ℝ) * cellW B D j) (penAt C₀ A B D j b n)
    hBpos htL hpen1
  have hsum := measureReal_add_measureReal_compl (μ := P) hmeas
  have hu1 : P.real (Set.univ : Set Ω) = 1 := by simp
  rw [hu1] at hsum
  have heq : {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
      (penGoodRec v0 (B (dyLen D j : ℝ)) (penAt C₀ A B D j b n)
        (z + (binK b n : ℝ) * cellW B D j)
        (relStart D j m) (relStart D j m + dyLen D j))ᶜ} =
      ({ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
        penGoodRec v0 (B (dyLen D j : ℝ)) (penAt C₀ A B D j b n)
          (z + (binK b n : ℝ) * cellW B D j)
          (relStart D j m) (relStart D j m + dyLen D j)})ᶜ := by
    ext ω
    simp
  rw [heq]
  linarith

lemma preimage_badRec_eq {Ω : Type*} (f : Ω → Counts × Marks)
    (C₀ A : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ) :
    f ⁻¹' badRec C₀ A v0 B z D J =
      ⋃ (j : ℕ), ⋃ (_ : j ∈ Finset.range (J + 1)), ⋃ (m : ℕ),
        ⋃ (_ : m ∈ Finset.range (2 ^ j)), ⋃ (n : ℕ),
          ({ω : Ω | f ω ∈ cellGood C₀ A v0 B z D j m true n}ᶜ ∪
           {ω : Ω | f ω ∈ cellGood C₀ A v0 B z D j m false n}ᶜ) := by
  ext ω
  simp [badRec]

/-- Per-cell probability bound for inner union of n and two branches. -/
def levelCostBound (C_pen c_pen C₀ : ℝ) (A : ℝ) (j : ℕ) : ℝ :=
  (2 * (C_pen * Real.exp (-((c_pen * C₀) * (A + (j : ℝ)))))) * (2 : ℝ) ^ j

lemma geomQ_pos (Kexp : ℝ) : 0 < 4 * Real.exp (-Kexp) :=
  mul_pos (by norm_num) (Real.exp_pos _)

lemma geomQ_pow_eq (Kexp : ℝ) (j : ℕ) :
    (4 * Real.exp (-Kexp)) ^ j = (4 : ℝ) ^ j * Real.exp (-(Kexp * (j : ℝ))) := by
  rw [mul_pow, ← Real.exp_natCast_mul,
    show (j : ℝ) * (-Kexp) = -(Kexp * (j : ℝ)) from by ring]

lemma cell_bad_union_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) {v0 t₀ : ℝ} {B : ℝ → ℝ} {C_pen c_pen : ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (hsqrt : ∀ s t : ℝ, 0 < s → s ≤ t → B t / B s ≤ Real.sqrt (t / s))
    (hIP : IntervalPenalty P N M v0 B t₀ C_pen c_pen)
    (w D : Time) (C₀ A z : ℝ) (j m : ℕ) (hm : m < 2 ^ j)
    (ht₀ : 0 < t₀) (htL : t₀ ≤ (dyLen D j : ℝ)) (hD_pos : 0 < (D : ℝ))
    (hCp : 0 < C_pen) (hKe : 2 ≤ c_pen * C₀) (hC₀ : 1 ≤ C₀) (hA : 1 ≤ A) :
    P.real (⋃ (n : ℕ),
      ({ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
        cellGood C₀ A v0 B z D j m true n}ᶜ ∪
       {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
        cellGood C₀ A v0 B z D j m false n}ᶜ)) ≤
      levelCostBound C_pen c_pen C₀ A j := by
  have hL_pos : 0 < (dyLen D j : ℝ) := lt_of_lt_of_le ht₀ htL
  have hLD : (dyLen D j : ℝ) ≤ (D : ℝ) := dyLen_le_D_real hD_pos
  have hr_pos : 0 < cellRatio B D j := cellRatio_pos hpos D j hL_pos hD_pos
  have hr1 : cellRatio B D j ≤ 1 := cellRatio_le_one hmono hpos D j hL_pos hLD
  have hr_inv_le : (cellRatio B D j)⁻¹ ≤ (2 : ℝ) ^ j := by
    have h1 := cellRatio_inv_le hpos hsqrt D j hL_pos hLD
    have hDdiv : (D : ℝ) / (dyLen D j : ℝ) = (2 : ℝ) ^ j := by
      rw [dyLen_coe]
      field_simp [ne_of_gt hD_pos]
    exact le_of_le_of_eq h1 hDdiv
  have hn_bound : ∀ n : ℕ, P.real
      ({ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
        cellGood C₀ A v0 B z D j m true n}ᶜ ∪
       {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
        cellGood C₀ A v0 B z D j m false n}ᶜ) ≤
      2 * binCost C_pen c_pen C₀ (cellRatio B D j) A j n := by
    intro n
    have hpen_t : 1 ≤ penAt C₀ A B D j true n :=
      penParam_ge_one hC₀ hA hr_pos.le j true n
    have hpen_f : 1 ≤ penAt C₀ A B D j false n :=
      penParam_ge_one hC₀ hA hr_pos.le j false n
    have hP1 := slab_cellGood_bad_le hM hIP w D C₀ A z j m hm true n
      (hpos _ hL_pos) htL hpen_t
    have hP2 := slab_cellGood_bad_le hM hIP w D C₀ A z j m hm false n
      (hpos _ hL_pos) htL hpen_f
    have hC1 : P.real {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
        cellGood C₀ A v0 B z D j m true n}ᶜ ≤
        binCost C_pen c_pen C₀ (cellRatio B D j) A j n :=
      le_trans hP1 (exp_binCost_bound (C_pen := C_pen) (c_pen := c_pen)
        (C₀ := C₀) (r := cellRatio B D j) (A := A) hCp.le hKe hr_pos hr1 j true n)
    have hC2 : P.real {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
        cellGood C₀ A v0 B z D j m false n}ᶜ ≤
        binCost C_pen c_pen C₀ (cellRatio B D j) A j n :=
      le_trans hP2 (exp_binCost_bound (C_pen := C_pen) (c_pen := c_pen)
        (C₀ := C₀) (r := cellRatio B D j) (A := A) hCp.le hKe hr_pos hr1 j false n)
    refine le_trans (measureReal_union_le (μ := P) _ _) ?_
    have hadd := add_le_add hC1 hC2
    linarith
  have hsum_n := measureReal_iUnion_le_tsum (P := P)
    (B := fun n : ℕ =>
      {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
        cellGood C₀ A v0 B z D j m true n}ᶜ ∪
      {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
        cellGood C₀ A v0 B z D j m false n}ᶜ)
    (c := fun n : ℕ => 2 * binCost C_pen c_pen C₀ (cellRatio B D j) A j n)
    (fun n => mul_nonneg (by norm_num) (binCost_nonneg hCp.le hr_pos j n))
    ((binCost_summable C_pen c_pen C₀ (cellRatio B D j) A j hr_pos).mul_left 2)
    hn_bound
  refine le_trans hsum_n ?_
  calc (∑' n : ℕ, 2 * binCost C_pen c_pen C₀ (cellRatio B D j) A j n)
      = 2 * (∑' n : ℕ, binCost C_pen c_pen C₀ (cellRatio B D j) A j n) :=
        tsum_mul_left
    _ ≤ 2 * ((C_pen * Real.exp (-((c_pen * C₀) * (A + (j : ℝ))))) *
          (cellRatio B D j)⁻¹) :=
        mul_le_mul_of_nonneg_left (binCost_tsum_le hCp.le hr_pos j) (by norm_num)
    _ ≤ levelCostBound C_pen c_pen C₀ A j := by
        have hM0 : 0 ≤ C_pen * Real.exp (-((c_pen * C₀) * (A + (j : ℝ)))) :=
          mul_nonneg hCp.le (Real.exp_pos _).le
        have hmul := mul_le_mul_of_nonneg_left hr_inv_le hM0
        unfold levelCostBound
        linarith

def cellBadΩ {Ω : Type*} (f : Ω → Counts × Marks) (C₀ A : ℝ) (v0 : ℝ)
    (B : ℝ → ℝ) (z : ℝ) (D : Time) (j m : ℕ) : Set Ω :=
  ⋃ (n : ℕ), ({ω : Ω | f ω ∈ cellGood C₀ A v0 B z D j m true n}ᶜ ∪
    {ω : Ω | f ω ∈ cellGood C₀ A v0 B z D j m false n}ᶜ)

def levelBadΩ {Ω : Type*} (f : Ω → Counts × Marks) (C₀ A : ℝ) (v0 : ℝ)
    (B : ℝ → ℝ) (z : ℝ) (D : Time) (j : ℕ) : Set Ω :=
  ⋃ (m : ℕ), ⋃ (_ : m ∈ Finset.range (2 ^ j)), cellBadΩ f C₀ A v0 B z D j m

def allBadΩ {Ω : Type*} (f : Ω → Counts × Marks) (C₀ A : ℝ) (v0 : ℝ)
    (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ) : Set Ω :=
  ⋃ (j : ℕ), ⋃ (_ : j ∈ Finset.range (J + 1)), levelBadΩ f C₀ A v0 B z D j

lemma preimage_badRec_eq_allBadΩ {Ω : Type*} (f : Ω → Counts × Marks)
    (C₀ A : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ) :
    f ⁻¹' badRec C₀ A v0 B z D J = allBadΩ f C₀ A v0 B z D J := by
  ext ω
  simp [allBadΩ, levelBadΩ, cellBadΩ, badRec]

lemma measurableSet_allBadΩ {Ω : Type*} [MeasurableSpace Ω] (f : Ω → Counts × Marks)
    (hf : Measurable f) (C₀ A : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ) :
    MeasurableSet (allBadΩ f C₀ A v0 B z D J) := by
  have hmeas : MeasurableSet (badRec C₀ A v0 B z D J) :=
    measurableSet_badRec C₀ A v0 B z D J
  rw [← preimage_badRec_eq_allBadΩ f C₀ A v0 B z D J]
  exact hmeas.preimage hf

def badTailConst (C_pen c_pen C₀ : ℝ) : ℝ :=
  (2 * C_pen) * (1 - 4 * Real.exp (-(c_pen * C₀)))⁻¹

lemma badTailConst_pos {C_pen c_pen C₀ : ℝ} (hCp : 0 < C_pen)
    (hq : 4 * Real.exp (-(c_pen * C₀)) < 1) :
    0 < badTailConst C_pen c_pen C₀ := by
  unfold badTailConst
  apply mul_pos (mul_pos (by norm_num) hCp)
  apply inv_pos.mpr
  linarith

lemma allBad_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) {v0 t₀ : ℝ} {B : ℝ → ℝ} {C_pen c_pen : ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (hsqrt : ∀ s t : ℝ, 0 < s → s ≤ t → B t / B s ≤ Real.sqrt (t / s))
    (hIP : IntervalPenalty P N M v0 B t₀ C_pen c_pen)
    (w D : Time) (C₀ A z : ℝ) (J : ℕ)
    (ht₀ : 0 < t₀) (htD : t₀ ≤ (D : ℝ)) (hLJ : t₀ ≤ (dyLen D J : ℝ))
    (hCp : 0 < C_pen) (hKe : 2 ≤ c_pen * C₀) (hC₀ : 1 ≤ C₀) (hA : 1 ≤ A)
    (hq : 4 * Real.exp (-(c_pen * C₀)) < 1) :
    P.real (allBadΩ (fun ω : Ω => modSlab (N ω) (marks (M ω)) w (w + D)) C₀ A v0 B z D J) ≤
      badTailConst C_pen c_pen C₀ * Real.exp (-((c_pen * C₀) * A)) := by
  have hD_pos : 0 < (D : ℝ) := lt_of_lt_of_le ht₀ htD
  have hcell : ∀ j m : ℕ, m < 2 ^ j → t₀ ≤ (dyLen D j : ℝ) →
      P.real (cellBadΩ (fun ω : Ω => modSlab (N ω) (marks (M ω)) w (w + D))
        C₀ A v0 B z D j m) ≤ levelCostBound C_pen c_pen C₀ A j := by
    intro j m hm htLj
    exact cell_bad_union_le hM hpos hmono hsqrt hIP w D C₀ A z j m hm ht₀ htLj
      hD_pos hCp hKe hC₀ hA
  have hlevel : ∀ j : ℕ, j ∈ Finset.range (J + 1) →
      P.real (levelBadΩ (fun ω : Ω => modSlab (N ω) (marks (M ω)) w (w + D))
        C₀ A v0 B z D j) ≤
      ((2 ^ j : ℕ) : ℝ) * levelCostBound C_pen c_pen C₀ A j := by
    intro j hj
    have hjJ : j ≤ J := by simpa using hj
    have hLJ_le : (dyLen D J : ℝ) ≤ (dyLen D j : ℝ) := by
      rw [dyLen_coe, dyLen_coe]
      apply (div_le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) J)
        (pow_pos (by norm_num : (0 : ℝ) < 2) j)).mpr
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjJ) hD_pos.le
    have h1 : P.real (levelBadΩ (fun ω : Ω => modSlab (N ω) (marks (M ω)) w (w + D))
        C₀ A v0 B z D j) ≤
        ∑ m ∈ Finset.range (2 ^ j), P.real (cellBadΩ
          (fun ω : Ω => modSlab (N ω) (marks (M ω)) w (w + D)) C₀ A v0 B z D j m) :=
      measureReal_biUnion_finset_le (μ := P) (Finset.range (2 ^ j)) _
    calc P.real (levelBadΩ (fun ω : Ω => modSlab (N ω) (marks (M ω)) w (w + D))
          C₀ A v0 B z D j)
        ≤ ∑ m ∈ Finset.range (2 ^ j), P.real (cellBadΩ
            (fun ω : Ω => modSlab (N ω) (marks (M ω)) w (w + D)) C₀ A v0 B z D j m) := h1
      _ ≤ ∑ _m ∈ Finset.range (2 ^ j), levelCostBound C_pen c_pen C₀ A j := by
          apply Finset.sum_le_sum
          intro m hm
          exact hcell j m (by simpa using hm) (le_trans hLJ hLJ_le)
      _ = ((2 ^ j : ℕ) : ℝ) * levelCostBound C_pen c_pen C₀ A j := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨Kexp, hKexp_def⟩ : ∃ x : ℝ, x = c_pen * C₀ := ⟨_, rfl⟩
  have hsummand : ∀ j : ℕ, ((2 ^ j : ℕ) : ℝ) * levelCostBound C_pen c_pen C₀ A j =
      ((2 * C_pen) * Real.exp (-(Kexp * A))) * (4 * Real.exp (-Kexp)) ^ j := by
    intro j
    have h2nat : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by norm_cast
    have h22 : (2 : ℝ) ^ j * (2 : ℝ) ^ j = (4 : ℝ) ^ j := by
      rw [← mul_pow, show (2 : ℝ) * 2 = 4 from by norm_num]
    have hexpA : Real.exp (-((c_pen * C₀) * (A + (j : ℝ)))) =
        Real.exp (-(Kexp * A)) * Real.exp (-(Kexp * (j : ℝ))) := by
      rw [← hKexp_def]
      rw [show -(Kexp * (A + (j : ℝ))) = -(Kexp * A) + -(Kexp * (j : ℝ)) from by ring,
        Real.exp_add]
    simp only [levelCostBound]
    rw [h2nat, hexpA, geomQ_pow_eq]
    rw [← h22]
    ring
  have houter1 : P.real (allBadΩ (fun ω : Ω => modSlab (N ω) (marks (M ω)) w (w + D))
      C₀ A v0 B z D J) ≤
      ∑ j ∈ Finset.range (J + 1), ((2 ^ j : ℕ) : ℝ) * levelCostBound C_pen c_pen C₀ A j := by
    have h1 : P.real (allBadΩ (fun ω : Ω => modSlab (N ω) (marks (M ω)) w (w + D))
        C₀ A v0 B z D J) ≤
        ∑ j ∈ Finset.range (J + 1), P.real (levelBadΩ
          (fun ω : Ω => modSlab (N ω) (marks (M ω)) w (w + D)) C₀ A v0 B z D j) :=
      measureReal_biUnion_finset_le (μ := P) (Finset.range (J + 1)) _
    exact le_trans h1 (Finset.sum_le_sum (fun j hj => hlevel j hj))
  have houter2 : P.real (allBadΩ (fun ω : Ω => modSlab (N ω) (marks (M ω)) w (w + D))
      C₀ A v0 B z D J) ≤
      ∑ j ∈ Finset.range (J + 1),
        ((2 * C_pen) * Real.exp (-(Kexp * A))) * (4 * Real.exp (-Kexp)) ^ j := by
    refine le_trans houter1 (le_of_eq (Finset.sum_congr rfl (fun j _ => hsummand j)))
  have hKpre0 : 0 ≤ (2 * C_pen) * Real.exp (-(Kexp * A)) :=
    mul_nonneg (mul_nonneg (by norm_num) hCp.le) (Real.exp_pos _).le
  have hq0 : 0 < 4 * Real.exp (-Kexp) := geomQ_pos Kexp
  have hq1 : 4 * Real.exp (-Kexp) < 1 := by
    rw [hKexp_def]
    exact hq
  calc P.real (allBadΩ (fun ω : Ω => modSlab (N ω) (marks (M ω)) w (w + D)) C₀ A v0 B z D J)
      ≤ ∑ j ∈ Finset.range (J + 1),
          ((2 * C_pen) * Real.exp (-(Kexp * A))) * (4 * Real.exp (-Kexp)) ^ j := houter2
    _ = ((2 * C_pen) * Real.exp (-(Kexp * A))) *
          (∑ j ∈ Finset.range (J + 1), (4 * Real.exp (-Kexp)) ^ j) := by
        rw [← Finset.mul_sum]
    _ ≤ ((2 * C_pen) * Real.exp (-(Kexp * A))) * (1 - 4 * Real.exp (-Kexp))⁻¹ :=
        mul_le_mul_of_nonneg_left (geom_partial_le hq0 hq1 J) hKpre0
    _ = badTailConst C_pen c_pen C₀ * Real.exp (-((c_pen * C₀) * A)) := by
        unfold badTailConst
        rw [hKexp_def]
        ring

end PhysicalModulus

end TetrominoDeposition.Cell
