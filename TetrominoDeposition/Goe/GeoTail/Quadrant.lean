/-
Le Chen. T4 of the short route, first part: the stationary geometric model on a rectangle. One
corner move, an involution that preserves the product law, gives the stationarity of every row
and column at once. Then the exact exponential moment of the height.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Goe.GeoTail

/-- The corner move: the two incoming edges and the weight give the two outgoing edges and the
reverse weight. -/
def corner (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (p.2.2 + (p.1 - p.2.1), p.2.2 + (p.2.1 - p.1), min p.1 p.2.1)

lemma corner_corner (p : ℕ × ℕ × ℕ) : corner (corner p) = p := by
  obtain ⟨u, v, w⟩ := p
  simp only [corner, Prod.mk.injEq]
  omega

/-- The weight of a corner is unchanged when the edge ratios have the ratio of the weight as
their product. -/
lemma corner_mass {a b s : ℝ} (h : a * b = s) (u v w : ℕ) :
    a ^ (w + (u - v)) * b ^ (w + (v - u)) * s ^ (min u v) = a ^ u * b ^ v * s ^ w := by
  subst h
  rcases le_total u v with e | e
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le e
    simp only [Nat.sub_eq_zero_of_le e, Nat.add_sub_cancel_left, min_eq_left e, mul_pow, pow_add]
    ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le e
    simp only [Nat.sub_eq_zero_of_le e, Nat.add_sub_cancel_left, min_eq_right e, mul_pow, pow_add]
    ring

variable {ι : Type*} [DecidableEq ι]

/-- The corner move at three coordinates of a configuration. -/
def turn (i j k : ι) (x : ι → ℕ) : ι → ℕ :=
  let c := corner (x i, x j, x k)
  Function.update (Function.update (Function.update x i c.1) j c.2.1) k c.2.2

lemma turn_turn {i j k : ι} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (x : ι → ℕ) :
    turn i j k (turn i j k x) = x := by
  have h := corner_corner (x i, x j, x k)
  have e1 : turn i j k x i = (corner (x i, x j, x k)).1 := by simp [turn, ij, ik]
  have e2 : turn i j k x j = (corner (x i, x j, x k)).2.1 := by simp [turn, jk]
  have e3 : turn i j k x k = (corner (x i, x j, x k)).2.2 := by simp [turn]
  funext l
  rw [turn, e1, e2, e3]
  simp only [Prod.mk.eta, h]
  by_cases hk : l = k
  · subst hk; simp
  by_cases hj : l = j
  · subst hj; simp [jk]
  by_cases hi : l = i
  · subst hi; simp [ij, ik]
  · simp [hk, hj, hi, turn]

/-- **The corner move preserves the product law.** The laws of the coordinates are given by their
masses c l * r l ^ n, with r i * r j = r k. -/
theorem turn_preserving [Fintype ι] {i j k : ι} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (μ : ι → Measure ℕ) [∀ l, SigmaFinite (μ l)] (c r : ι → ℝ) (c0 : ∀ l, 0 ≤ c l)
    (r0 : ∀ l, 0 ≤ r l) (hμ : ∀ l n, μ l {n} = ENNReal.ofReal (c l * r l ^ n))
    (h : r i * r j = r k) : MeasurePreserving (turn i j k) (Measure.pi μ) (Measure.pi μ) := by
  have mf : Measurable (turn i j k : (ι → ℕ) → ι → ℕ) := measurable_of_countable _
  refine ⟨mf, Measure.ext_of_singleton fun x => ?_⟩
  rw [Measure.map_apply mf (measurableSet_singleton x)]
  have pre : turn i j k ⁻¹' {x} = {turn i j k x} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · rintro rfl; exact (turn_turn ij ik jk y).symm
    · rintro rfl; exact turn_turn ij ik jk x
  have mass (y : ι → ℕ) : Measure.pi μ {y} = ENNReal.ofReal (∏ l, c l * r l ^ y l) := by
    rw [← univ_pi_singleton, Measure.pi_pi,
      ENNReal.ofReal_prod_of_nonneg fun l _ => mul_nonneg (c0 l) (pow_nonneg (r0 l) _)]
    exact Finset.prod_congr rfl fun l _ => hμ l _
  rw [pre, mass, mass]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 1
  have split (y : ι → ℕ) : ∏ l, r l ^ y l =
      r i ^ y i * r j ^ y j * r k ^ y k * ∏ l ∈ (({i, j, k} : Finset ι))ᶜ, r l ^ y l := by
    rw [← Finset.prod_mul_prod_compl {i, j, k}, Finset.prod_insert (by simp [ij, ik]),
      Finset.prod_pair jk]
    ring
  rw [split, split]
  congr 1
  · have e1 : turn i j k x i = x k + (x i - x j) := by simp [turn, ij, ik, corner]
    have e2 : turn i j k x j = x k + (x j - x i) := by simp [turn, jk, corner]
    have e3 : turn i j k x k = min (x i) (x j) := by simp [turn, corner]
    rw [e1, e2, e3]
    exact corner_mass h _ _ _
  · refine Finset.prod_congr rfl fun l hl => ?_
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    simp [turn, hl.1, hl.2.1, hl.2.2]

/-! ### The rectangle -/

/-- The slots of a rectangle: the bottom edges, the left edges and the weights. -/
abbrev Slot (m n : ℕ) := Fin (m + 1) ⊕ Fin (n + 1) ⊕ Fin (m + 1) × Fin (n + 1)

variable {m n : ℕ}

def bot (i : ℕ) : Slot m n := .inl (Fin.ofNat (m + 1) i)
def left (j : ℕ) : Slot m n := .inr (.inl (Fin.ofNat (n + 1) j))
def cell (i j : ℕ) : Slot m n := .inr (.inr (Fin.ofNat (m + 1) i, Fin.ofNat (n + 1) j))

lemma ofNat_inj {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    Fin.ofNat (k + 1) i = Fin.ofNat (k + 1) j ↔ i = j := by
  rw [Fin.ext_iff]
  simp [Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi), Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj)]

/-- The heights of the model with boundary. -/
def height (x : Slot m n → ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | 0, j + 1 => height x 0 j + x (left j)
  | i + 1, 0 => height x i 0 + x (bot i)
  | i + 1, j + 1 => max (height x i (j + 1)) (height x (i + 1) j) + x (cell i j)

lemma turn_other {ι : Type*} [DecidableEq ι] {i j k l : ι} (x : ι → ℕ) (hi : l ≠ i) (hj : l ≠ j)
    (hk : l ≠ k) : turn i j k x l = x l := by simp [turn, hi, hj, hk]

/-- The first j cells of the column i. -/
def column (i : ℕ) : ℕ → (Slot m n → ℕ) → Slot m n → ℕ
  | 0, x => x
  | j + 1, x => turn (bot i) (left j) (cell i j) (column i j x)

/-- The first i columns, in full. -/
def sweep : ℕ → (Slot m n → ℕ) → Slot m n → ℕ
  | 0, x => x
  | i + 1, x => column i (n + 1) (sweep i x)

/-- The state inside the column i, after j cells. -/
structure Inside (x y : Slot m n → ℕ) (i j : ℕ) : Prop where
  bottom : height x (i + 1) j = height x i j + y (bot i)
  done : ∀ j' < j, height x (i + 1) (j' + 1) = height x (i + 1) j' + y (left j')
  todo : ∀ j', j ≤ j' → j' ≤ n → height x i (j' + 1) = height x i j' + y (left j')
  bots : ∀ i', i < i' → i' ≤ m → y (bot i') = x (bot i')
  now : ∀ j', j ≤ j' → j' ≤ n → y (cell i j') = x (cell i j')
  cells : ∀ i' j', i < i' → i' ≤ m → j' ≤ n → y (cell i' j') = x (cell i' j')

lemma inside_step {x y : Slot m n → ℕ} {i j : ℕ} (hi : i ≤ m) (hj : j ≤ n)
    (h : Inside x y i j) : Inside x (turn (bot i) (left j) (cell i j) y) i (j + 1) := by
  have b := h.bottom
  have l := h.todo j le_rfl hj
  have w := h.now j le_rfl hj
  have eb : turn (bot i) (left j) (cell i j) y (bot i) =
      y (cell i j) + (y (bot i) - y (left j)) := by simp [turn, corner, bot, left, cell]
  have el : turn (bot i) (left j) (cell i j) y (left j) =
      y (cell i j) + (y (left j) - y (bot i)) := by simp [turn, corner, bot, left, cell]
  have ob (i' : ℕ) (h1 : i' ≤ m) (h2 : i' ≠ i) :
      turn (bot i) (left j) (cell i j) y (bot i') = y (bot i') := by
    refine turn_other y (fun e => h2 ?_) (by simp [bot, left]) (by simp [bot, cell])
    exact (ofNat_inj h1 hi).1 (Sum.inl.inj e)
  have ol (j' : ℕ) (h1 : j' ≤ n) (h2 : j' ≠ j) :
      turn (bot i) (left j) (cell i j) y (left j') = y (left j') := by
    refine turn_other y (by simp [bot, left]) (fun e => h2 ?_) (by simp [left, cell])
    exact (ofNat_inj h1 hj).1 (Sum.inl.inj (Sum.inr.inj e))
  have oc (i' j' : ℕ) (h1 : i' ≤ m) (h2 : j' ≤ n) (h3 : i' ≠ i ∨ j' ≠ j) :
      turn (bot i) (left j) (cell i j) y (cell i' j') = y (cell i' j') := by
    refine turn_other y (by simp [bot, cell]) (by simp [left, cell]) fun e => ?_
    have e := Prod.ext_iff.1 (Sum.inr.inj (Sum.inr.inj e))
    have := (ofNat_inj h1 hi).1 e.1
    have := (ofNat_inj h2 hj).1 e.2
    omega
  have top : height x (i + 1) (j + 1) =
      max (height x i (j + 1)) (height x (i + 1) j) + x (cell i j) := by rw [height]
  refine ⟨?_, fun j' hj' => ?_, fun j' h1 h2 => ?_, fun i' h1 h2 => ?_, fun j' h1 h2 => ?_,
    fun i' j' h1 h2 h3 => ?_⟩
  · rw [eb]; omega
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h1 | rfl
    · rw [ol j' (by omega) (by omega)]; exact h.done j' h1
    · rw [el]; omega
  · rw [ol j' h2 (by omega)]; exact h.todo j' (by omega) h2
  · rw [ob i' h2 (by omega)]; exact h.bots i' h1 h2
  · rw [oc i j' hi h2 (by omega)]; exact h.now j' (by omega) h2
  · rw [oc i' j' h2 h3 (by omega)]; exact h.cells i' j' h1 h2 h3

/-- The state after i columns. -/
structure After (x y : Slot m n → ℕ) (i : ℕ) : Prop where
  lefts : ∀ j ≤ n, height x i (j + 1) = height x i j + y (left j)
  bots : ∀ i', i ≤ i' → i' ≤ m → y (bot i') = x (bot i')
  cells : ∀ i' j', i ≤ i' → i' ≤ m → j' ≤ n → y (cell i' j') = x (cell i' j')

lemma after_sweep (x : Slot m n → ℕ) (i : ℕ) (hi : i ≤ m + 1) : After x (sweep i x) i := by
  induction i with
  | zero => exact ⟨fun j _ => by rw [height]; rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | succ i ih =>
    have a := ih (by omega)
    have inn (j : ℕ) (hj : j ≤ n + 1) : Inside x (column i j (sweep i x)) i j := by
      induction j with
      | zero =>
        refine ⟨?_, fun _ h => absurd h (Nat.not_lt_zero _), fun j _ h => a.lefts j h,
          fun i' h1 h2 => a.bots i' h1.le h2, fun j _ h => a.cells i j le_rfl (by omega) h,
          fun i' j' h1 h2 h3 => a.cells i' j' h1.le h2 h3⟩
        change height x (i + 1) 0 = height x i 0 + sweep i x (bot i)
        rw [a.bots i le_rfl (by omega), height]
      | succ j ij => exact inside_step (by omega) (by omega) (ij (by omega))
    have f := inn (n + 1) le_rfl
    exact ⟨fun j hj => f.done j (by omega), fun i' h1 h2 => f.bots i' h1 h2,
      fun i' j' h1 h2 h3 => f.cells i' j' h1 h2 h3⟩

/-- The height at the corner is the bottom sum plus the sum of the right edges. -/
theorem height_eq (x : Slot m n → ℕ) (i j : ℕ) (hi : i ≤ m + 1) (hj : j ≤ n + 1) :
    height x i j = ∑ k ∈ Finset.range i, x (bot k) +
      ∑ k ∈ Finset.range j, sweep i x (left k) := by
  have b (i : ℕ) : height x i 0 = ∑ k ∈ Finset.range i, x (bot k) := by
    induction i with
    | zero => simp [height]
    | succ i ih => rw [height, ih, Finset.sum_range_succ]
  induction j with
  | zero => simp [b]
  | succ j ih =>
    rw [(after_sweep x i hi).lefts j (by omega), ih (by omega), Finset.sum_range_succ, add_assoc]

/-- **Stationarity.** The sweep preserves the product law when the ratios of the two kinds of
edges have the ratio of the weights as their product. -/
theorem sweep_preserving (μ : Slot m n → Measure ℕ) [∀ l, SigmaFinite (μ l)]
    (c r : Slot m n → ℝ) (c0 : ∀ l, 0 ≤ c l) (r0 : ∀ l, 0 ≤ r l)
    (hμ : ∀ l k, μ l {k} = ENNReal.ofReal (c l * r l ^ k))
    (h : ∀ i j, r (bot i) * r (left j) = r (cell i j)) (i : ℕ) :
    MeasurePreserving (sweep i) (Measure.pi μ) (Measure.pi μ) := by
  have col (i j : ℕ) : MeasurePreserving (column (m := m) (n := n) i j)
      (Measure.pi μ) (Measure.pi μ) := by
    induction j with
    | zero => exact MeasurePreserving.id _
    | succ j ih =>
      exact (turn_preserving (by simp [bot, left]) (by simp [bot, cell]) (by simp [left, cell])
        μ c r c0 r0 hμ (h i j)).comp ih
  induction i with
  | zero => exact MeasurePreserving.id _
  | succ i ih => exact (col i (n + 1)).comp ih

/-! ### The exponential moment -/

/-- The geometric law of ratio s, by its masses. -/
def geo (s : ℝ) : Measure ℕ :=
  Measure.sum fun k => ENNReal.ofReal ((1 - s) * s ^ k) • Measure.dirac k

lemma geo_singleton (s : ℝ) (k : ℕ) : geo s {k} = ENNReal.ofReal ((1 - s) * s ^ k) :=
  Measure.sum_smul_dirac_singleton

lemma lintegral_geo (s : ℝ) (f : ℕ → ENNReal) :
    ∫⁻ k, f k ∂geo s = ∑' k, ENNReal.ofReal ((1 - s) * s ^ k) * f k := by
  rw [geo, lintegral_sum_measure]
  simp

/-- The moment generating function of a geometric law. -/
lemma geo_moment {s t : ℝ} (s0 : 0 ≤ s) (s1 : s < 1) (t0 : 0 ≤ t) (h : s * t < 1) :
    ∫⁻ k, ENNReal.ofReal (t ^ k) ∂geo s = ENNReal.ofReal ((1 - s) / (1 - s * t)) := by
  have g := (hasSum_geometric_of_lt_one (mul_nonneg s0 t0) h).mul_left (1 - s)
  have e (k : ℕ) : ENNReal.ofReal ((1 - s) * s ^ k) * ENNReal.ofReal (t ^ k) =
      ENNReal.ofReal ((1 - s) * (s * t) ^ k) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (by linarith) (pow_nonneg s0 _)), mul_pow, mul_assoc]
  simp_rw [lintegral_geo, e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by linarith)
    (pow_nonneg (mul_nonneg s0 t0) _)) g.summable, g.tsum_eq, div_eq_mul_inv]

lemma geo_prob {s : ℝ} (s0 : 0 ≤ s) (s1 : s < 1) : IsProbabilityMeasure (geo s) := by
  constructor
  have := geo_moment (t := 1) s0 s1 zero_le_one (by simpa using s1)
  simpa [div_self (by linarith : 1 - s ≠ 0)] using this

/-- The ratio of each slot. -/
def ratio (a b s : ℝ) : Slot m n → ℝ := Sum.elim (fun _ => a) (Sum.elim (fun _ => b) fun _ => s)

/-- The model with boundary ratios a, b and weights of ratio s. -/
def model (m n : ℕ) (a b s : ℝ) : Measure (Slot m n → ℕ) := Measure.pi fun l => geo (ratio a b s l)

instance (s : ℝ) : SFinite (geo s) := by unfold geo; infer_instance

/-- **The exponential moment of the height**, exactly. -/
theorem height_moment {a a' b t : ℝ} (a0 : 0 < a) (a1 : a < 1) (b0 : 0 < b) (b1 : b < 1)
    (a0' : 0 < a') (a1' : a' < 1) (t0 : 0 < t) (ht : a' * t = a) (hb : b * t < 1) :
    ∫⁻ x, ENNReal.ofReal (t ^ height x (m + 1) (n + 1)) ∂model m n a' b (a * b) =
      ENNReal.ofReal (((1 - a') / (1 - a)) ^ (m + 1) * ((1 - b) / (1 - b * t)) ^ (n + 1)) := by
  have s0 : 0 < a * b := mul_pos a0 b0
  have s1 : a * b < 1 := by nlinarith
  have rp (α : ℝ) (α0 : 0 < α) (α1 : α < 1) (l : Slot m n) :
      0 ≤ ratio α b (a * b) l ∧ ratio α b (a * b) l < 1 := by
    rcases l with l | l | l <;> simp [ratio] <;> constructor <;> linarith
  have p1 (l : Slot m n) : IsProbabilityMeasure (geo (ratio a b (a * b) l)) :=
    geo_prob (rp a a0 a1 l).1 (rp a a0 a1 l).2
  have p2 (l : Slot m n) : IsProbabilityMeasure (geo (ratio a' b (a * b) l)) :=
    geo_prob (rp a' a0' a1' l).1 (rp a' a0' a1' l).2
  -- the change of the bottom parameter
  set q := (1 - a') / (1 - a) with hq
  have q0 : 0 < q := div_pos (by linarith) (by linarith)
  have mass (α : ℝ) (α0 : 0 < α) (α1 : α < 1) (x : Slot m n → ℕ)
      [∀ l : Slot m n, IsProbabilityMeasure (geo (ratio α b (a * b) l))] :
      model m n α b (a * b) {x} = ENNReal.ofReal (∏ l, (1 - ratio α b (a * b) l) *
        ratio α b (a * b) l ^ x l) := by
    rw [model, ← univ_pi_singleton, Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg fun l _ =>
      mul_nonneg (by linarith [(rp α α0 α1 l).2]) (pow_nonneg (rp α α0 α1 l).1 _)]
    exact Finset.prod_congr rfl fun l _ => geo_singleton _ _
  have change (x : Slot m n → ℕ) : ENNReal.ofReal (t ^ (∑ k : Fin (m + 1), x (.inl k))) *
      model m n a' b (a * b) {x} = ENNReal.ofReal (q ^ (m + 1)) * model m n a b (a * b) {x} := by
    rw [mass a' a0' a1', mass a a0 a1, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [Fintype.prod_sum_type, ratio, Sum.elim_inl, Sum.elim_inr]
    have hbot : t ^ (∑ k : Fin (m + 1), x (.inl k)) *
        ∏ k : Fin (m + 1), (1 - a') * a' ^ x (.inl k) =
        q ^ (m + 1) * ∏ k : Fin (m + 1), (1 - a) * a ^ x (.inl k) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
        show q ^ (m + 1) = ∏ _k : Fin (m + 1), q by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      have ne : 1 - a ≠ 0 := by linarith
      have pw : a ^ x (.inl k) = a' ^ x (.inl k) * t ^ x (.inl k) := by rw [← ht, mul_pow]
      rw [pw, hq]
      field_simp
    rw [← mul_assoc, hbot, mul_assoc]
  have hs (x : Slot m n → ℕ) : height x (m + 1) (n + 1) = ∑ k : Fin (m + 1), x (.inl k) +
      ∑ k : Fin (n + 1), sweep (m + 1) x (.inr (.inl k)) := by
    rw [height_eq x _ _ le_rfl le_rfl, Finset.sum_range, Finset.sum_range]
    simp [bot, left]
  have sp := sweep_preserving (m := m) (n := n) (fun l => geo (ratio a b (a * b) l))
    (fun l => 1 - ratio a b (a * b) l) (ratio a b (a * b)) (fun l => by linarith [(rp a a0 a1 l).2])
    (fun l => (rp a a0 a1 l).1) (fun l k => geo_singleton _ k)
    (fun i j => by simp [ratio, bot, left, cell]) (m + 1)
  calc ∫⁻ x, ENNReal.ofReal (t ^ height x (m + 1) (n + 1)) ∂model m n a' b (a * b)
      = ∑' x, ENNReal.ofReal (t ^ height x (m + 1) (n + 1)) * model m n a' b (a * b) {x} :=
        lintegral_countable' _
    _ = ∑' x, ENNReal.ofReal (q ^ (m + 1)) *
        (ENNReal.ofReal (t ^ ∑ k : Fin (n + 1), sweep (m + 1) x (.inr (.inl k))) *
          model m n a b (a * b) {x}) := by
        refine tsum_congr fun x => ?_
        rw [hs, pow_add, ENNReal.ofReal_mul (by positivity), mul_left_comm (ENNReal.ofReal (q ^ _)),
          ← change x]
        ring
    _ = ENNReal.ofReal (q ^ (m + 1)) *
        ∫⁻ x, ENNReal.ofReal (t ^ ∑ k : Fin (n + 1), sweep (m + 1) x (.inr (.inl k)))
          ∂model m n a b (a * b) := by
        rw [ENNReal.tsum_mul_left, ← lintegral_countable']
    _ = ENNReal.ofReal (q ^ (m + 1)) *
        ∫⁻ x, ENNReal.ofReal (t ^ ∑ k : Fin (n + 1), x (.inr (.inl k))) ∂model m n a b (a * b) := by
        congr 1
        exact sp.lintegral_comp (f := fun x : Slot m n → ℕ =>
          ENNReal.ofReal (t ^ ∑ k : Fin (n + 1), x (.inr (.inl k)))) (measurable_of_countable _)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity)]
        congr 1
        let f : Slot m n → ℕ → ENNReal :=
          Sum.elim (fun _ _ => 1) (Sum.elim (fun _ k => ENNReal.ofReal (t ^ k)) fun _ _ => 1)
        have e (x : Slot m n → ℕ) : ENNReal.ofReal (t ^ ∑ k : Fin (n + 1), x (.inr (.inl k))) =
            ∏ l, f l (x l) := by
          simp only [Fintype.prod_sum_type, f, Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one,
            one_mul, mul_one]
          rw [← Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
        simp_rw [e]
        have ind : iIndepFun (fun (l : Slot m n) (x : Slot m n → ℕ) => f l (x l))
            (model m n a b (a * b)) :=
          iIndepFun_pi (X := f) fun l => (measurable_of_countable (f l)).aemeasurable
        have one (l : Slot m n) : ∫⁻ x, f l (x l) ∂model m n a b (a * b) =
            ∫⁻ k, f l k ∂geo (ratio a b (a * b) l) :=
          (measurePreserving_eval (fun l => geo (ratio a b (a * b) l)) l).lintegral_comp
            (measurable_of_countable (f l))
        rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ ind
          (fun l => measurable_of_countable _)]
        simp_rw [one]
        have ua : geo a univ = 1 := (geo_prob a0.le a1).measure_univ
        have us : geo (a * b) univ = 1 := (geo_prob s0.le s1).measure_univ
        simp only [Fintype.prod_sum_type, f, Sum.elim_inl, Sum.elim_inr, lintegral_one, ratio,
          ua, us, Finset.prod_const_one, one_mul, mul_one]
        rw [geo_moment b0.le b1 t0.le hb, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_pow (div_nonneg (by linarith) (by linarith))]

end TetrominoDeposition.Goe.GeoTail
