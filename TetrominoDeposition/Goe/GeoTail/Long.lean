/-
Le Chen. T4 of the short route: the long exits. A bottom-first path that leaves the bottom at a
column k ≥ K is a bottom-first path of the stationary model on the last m - K columns.

Larger left edges make a long exit less likely. This is a comparison in the left edges only,
since the bottom edges and the cells stand on both sides of the inequality. The two models are
therefore coupled by one uniform variable at each slot: equal ratios give equal values.
-/
module

public import TetrominoDeposition.Goe.GeoTail.Exit
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Goe.GeoTail

/-! ### One uniform variable for all geometric laws -/

/-- The geometric variable of ratio s read from a uniform variable u. -/
def quant (s u : ℝ) : ℕ := ⌊Real.log u / Real.log s⌋₊

lemma quant_mono {s t : ℝ} (s0 : 0 < s) (st : s ≤ t) (t1 : t < 1) (u : ℝ) :
    quant s u ≤ quant t u := by
  have ls : Real.log s < 0 := Real.log_neg s0 (st.trans_lt t1)
  have lt : Real.log t < 0 := Real.log_neg (s0.trans_le st) t1
  have hl : Real.log s ≤ Real.log t := Real.log_le_log s0 st
  rcases le_total (Real.log u) 0 with h | h
  · refine Nat.floor_le_floor ?_
    rw [← neg_div_neg_eq, ← neg_div_neg_eq (Real.log u) (Real.log t)]
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  · rw [quant, Nat.floor_of_nonpos (div_nonpos_of_nonneg_of_nonpos h ls.le)]
    exact Nat.zero_le _

lemma le_quant {s u : ℝ} (s0 : 0 < s) (s1 : s < 1) (hu : u ∈ Ioc (0 : ℝ) 1) (k : ℕ) :
    k ≤ quant s u ↔ u ≤ s ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hu.2
  · rw [quant, Nat.le_floor_iff' hk.ne', le_div_iff_of_neg (Real.log_neg s0 s1), ← Real.log_pow,
      Real.log_le_log_iff hu.1 (pow_pos s0 k)]

lemma measurable_quant (s : ℝ) : Measurable (quant s) :=
  Nat.measurable_floor.comp (Real.measurable_log.div_const _)

/-- The uniform law on (0, 1]. -/
def unif : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

lemma quant_law {s : ℝ} (s0 : 0 < s) (s1 : s < 1) : unif.map (quant s) = geo s := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply (measurable_quant s) (measurableSet_singleton k), geo_singleton, unif,
    Measure.restrict_apply (measurable_quant s (measurableSet_singleton k))]
  have e : quant s ⁻¹' {k} ∩ Ioc 0 1 = Ioc (s ^ (k + 1)) (s ^ k) := by
    ext u
    constructor
    · rintro ⟨h, hu⟩
      have h : quant s u = k := h
      refine ⟨lt_of_not_ge fun c => ?_, (le_quant s0 s1 hu k).1 h.ge⟩
      have := (le_quant s0 s1 hu (k + 1)).2 c
      omega
    · rintro ⟨h1, h2⟩
      have hu : u ∈ Ioc (0 : ℝ) 1 :=
        ⟨(pow_pos s0 _).trans h1, h2.trans (pow_le_one₀ s0.le s1.le)⟩
      refine ⟨?_, hu⟩
      have a := (le_quant s0 s1 hu k).2 h2
      have b : ¬ k + 1 ≤ quant s u := fun c => h1.not_ge ((le_quant s0 s1 hu (k + 1)).1 c)
      change quant s u = k
      omega
  rw [e, Real.volume_Ioc]
  congr 1
  ring

/-- **The coupling.** Two products of geometric laws are compared through the same uniform
variables. -/
theorem pi_couple {ι : Type*} [Fintype ι] {r r' : ι → ℝ} (hr : ∀ l, 0 < r l ∧ r l < 1)
    (hr' : ∀ l, 0 < r' l ∧ r' l < 1) {A A' : Set (ι → ℕ)}
    (h : ∀ u : ι → ℝ, (fun l => quant (r' l) (u l)) ∈ A' → (fun l => quant (r l) (u l)) ∈ A) :
    Measure.pi (fun l => geo (r' l)) A' ≤ Measure.pi (fun l => geo (r l)) A := by
  have law {s : ι → ℝ} (hs : ∀ l, 0 < s l ∧ s l < 1) : Measure.pi (fun l => geo (s l)) =
      (Measure.pi fun _ : ι => unif).map fun u l => quant (s l) (u l) := by
    have sf (l : ι) : SigmaFinite (unif.map (quant (s l))) := by
      rw [quant_law (hs l).1 (hs l).2]
      have := geo_prob (hs l).1.le (hs l).2
      infer_instance
    rw [Measure.pi_map_pi fun l => (measurable_quant (s l)).aemeasurable]
    exact congrArg Measure.pi (funext fun l => (quant_law (hs l).1 (hs l).2).symm)
  have me (s : ι → ℝ) : Measurable fun (u : ι → ℝ) l => quant (s l) (u l) :=
    measurable_pi_iff.2 fun l => (measurable_quant (s l)).comp (measurable_pi_apply l)
  rw [law hr, law hr', Measure.map_apply (me r') (to_countable A').measurableSet,
    Measure.map_apply (me r) (to_countable A).measurableSet]
  exact measure_mono h

variable {m n : ℕ}

/-! ### The left edges -/

lemma long_height_mono {x y : Slot m n → ℕ} (h : ∀ l, x l ≤ y l) (p q : ℕ) :
    height x p q ≤ height y p q := by
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => rw [height, height]
    | succ q iq => rw [height, height]; exact Nat.add_le_add iq (h _)
  | succ p ip =>
    induction q with
    | zero => rw [height, height]; exact Nat.add_le_add (ip 0) (h _)
    | succ q iq =>
      rw [height, height]
      exact Nat.add_le_add (max_le_max (ip (q + 1)) iq) (h _)

/-- Some path that leaves the bottom at a column k ≥ K is a best path. -/
def LongExit (K : ℕ) (x : Slot m n → ℕ) : Prop := ∃ k, K ≤ k ∧ k ≤ m ∧
  height x (m + 1) (n + 1) ≤
    ∑ i ∈ Finset.range (k + 1), x (bot i) + grow (shift k (cellsOf x)) (m + 1 - k) (n + 1)

/-- A long exit persists when the left edges decrease. -/
lemma LongExit.of_left {K : ℕ} {x y : Slot m n → ℕ} (hl : ∀ l, x l ≤ y l)
    (hb : ∀ i, x (bot i) = y (bot i)) (hc : ∀ i j, x (cell i j) = y (cell i j))
    (h : LongExit K y) : LongExit K x := by
  obtain ⟨k, h1, h2, h3⟩ := h
  have c : cellsOf x = cellsOf y := funext fun p => funext fun q => hc p q
  refine ⟨k, h1, h2, (long_height_mono hl _ _).trans ?_⟩
  rw [c, Finset.sum_congr rfl fun i _ => hb i]
  exact h3

/-! ### The last columns -/

/-- The slots of the last m - K columns. The left edges stand for the column K. -/
def keep (K : ℕ) : Slot (m - K) n → Slot m n :=
  Sum.elim (fun i => bot (K + i)) (Sum.elim (fun j => left j) fun c => cell (K + c.1) c.2)

lemma keep_injective {K : ℕ} (hK : K ≤ m) :
    Function.Injective (keep K : Slot (m - K) n → Slot m n) := by
  rintro (i | i | ⟨i, j⟩) (i' | i' | ⟨i', j'⟩) h
  · have h' : Fin.ofNat (m + 1) (K + i) = Fin.ofNat (m + 1) (K + i') := Sum.inl.inj h
    have := (ofNat_inj (by omega) (by omega)).1 h'
    exact congrArg _ (Fin.ext (by omega))
  · exact absurd h (by simp [keep, bot, left])
  · exact absurd h (by simp [keep, bot, cell])
  · exact absurd h (by simp [keep, bot, left])
  · have h' : Fin.ofNat (n + 1) i = Fin.ofNat (n + 1) i' := Sum.inl.inj (Sum.inr.inj h)
    have := (ofNat_inj (by omega) (by omega)).1 h'
    exact congrArg _ (congrArg _ (Fin.ext (by omega)))
  · exact absurd h (by simp [keep, left, cell])
  · exact absurd h (by simp [keep, bot, cell])
  · exact absurd h (by simp [keep, left, cell])
  · have h' : (Fin.ofNat (m + 1) (K + i), Fin.ofNat (n + 1) j) =
        (Fin.ofNat (m + 1) (K + i'), Fin.ofNat (n + 1) j') := Sum.inr.inj (Sum.inr.inj h)
    have h' := Prod.ext_iff.1 h'
    have h1 := (ofNat_inj (by omega) (by omega)).1 h'.1
    have h2 := (ofNat_inj (by omega) (by omega)).1 h'.2
    exact congrArg _ (congrArg _ (Prod.ext (Fin.ext (by simp only; omega))
      (Fin.ext (by simp only; omega))))

/-- The model on the last m - K columns, seen from the column K. -/
def rest (K : ℕ) (x : Slot m n → ℕ) : Slot (m - K) n → ℕ := fun l => sweep K x (keep K l)

lemma ofNat_val {k i : ℕ} (h : i ≤ k) : ((Fin.ofNat (k + 1) i : Fin (k + 1)) : ℕ) = i :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

lemma rest_bot {K i : ℕ} (hK : K ≤ m) (x : Slot m n → ℕ) (hi : i ≤ m - K) :
    rest K x (bot i) = x (bot (K + i)) := by
  change sweep K x (bot (K + ((Fin.ofNat (m - K + 1) i : Fin (m - K + 1)) : ℕ))) = _
  rw [ofNat_val hi]
  exact (after_sweep x K (by omega)).bots _ (by omega) (by omega)

lemma rest_left {K j : ℕ} (x : Slot m n → ℕ) (hj : j ≤ n) :
    rest K x (left j) = sweep K x (left j) := by
  change sweep K x (left ((Fin.ofNat (n + 1) j : Fin (n + 1)) : ℕ)) = _
  rw [ofNat_val hj]

lemma rest_cell {K i j : ℕ} (hK : K ≤ m) (x : Slot m n → ℕ) (hi : i ≤ m - K) (hj : j ≤ n) :
    rest K x (cell i j) = x (cell (K + i) j) := by
  change sweep K x (cell (K + ((Fin.ofNat (m - K + 1) i : Fin (m - K + 1)) : ℕ))
    ((Fin.ofNat (n + 1) j : Fin (n + 1)) : ℕ)) = _
  rw [ofNat_val hi, ofNat_val hj]
  exact (after_sweep x K (by omega)).cells _ _ (by omega) (by omega) hj

/-- The heights after the column K are those of the last columns, up to the first K bottom edges. -/
theorem height_rest {K : ℕ} (hK : K ≤ m) (x : Slot m n → ℕ) (i j : ℕ) (hi : i ≤ m - K + 1)
    (hj : j ≤ n + 1) :
    height x (K + i) j = ∑ k ∈ Finset.range K, x (bot k) + height (rest K x) i j := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => simpa [height] using height_eq x K 0 (by omega) (by omega)
    | succ j ij =>
      have a := (after_sweep x K (by omega)).lefts j (by omega)
      have b := ij (by omega)
      rw [height, rest_left x (by omega)]
      simp only [add_zero] at b ⊢
      omega
  | succ i ih =>
    induction j with
    | zero =>
      have a := ih 0 (by omega) (by omega)
      rw [← add_assoc, height, height, rest_bot hK x (by omega)]
      omega
    | succ j ij =>
      have a := ih (j + 1) (by omega) hj
      have b := ij (by omega)
      rw [← add_assoc] at b ⊢
      rw [height, height, rest_cell hK x (by omega) (by omega)]
      omega

/-- The last columns of the stationary model are a stationary model. -/
theorem rest_law {a b : ℝ} {K : ℕ} (hK : K ≤ m) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) :
    (model m n a b (a * b)).map (rest K) = model (m - K) n a b (a * b) := by
  have s0 : 0 < a * b := mul_pos ha.1 hb.1
  have s1 : a * b < 1 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  have rp (l : Slot m n) : 0 ≤ ratio a b (a * b) l ∧ ratio a b (a * b) l < 1 := by
    rcases l with l | l | l
    exacts [⟨ha.1.le, ha.2⟩, ⟨hb.1.le, hb.2⟩, ⟨s0.le, s1⟩]
  have pr (l : Slot m n) : IsProbabilityMeasure (geo (ratio a b (a * b) l)) :=
    geo_prob (rp l).1 (rp l).2
  have : IsProbabilityMeasure (model m n a b (a * b)) := by unfold model; infer_instance
  have sw : MeasurePreserving (sweep K) (model m n a b (a * b)) (model m n a b (a * b)) :=
    sweep_preserving (fun l => geo (ratio a b (a * b) l)) (fun l => 1 - ratio a b (a * b) l)
      (ratio a b (a * b)) (fun l => by linarith [(rp l).2]) (fun l => (rp l).1)
      (fun l k => geo_singleton _ k) (fun i j => by simp [ratio, bot, left, cell]) K
  have ind : iIndepFun (fun (l : Slot m n) (x : Slot m n → ℕ) => x l) (model m n a b (a * b)) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have sel : (model m n a b (a * b)).map (fun x (l : Slot (m - K) n) => x (keep K l)) =
      model (m - K) n a b (a * b) := by
    have e := (iIndepFun_iff_map_fun_eq_pi_map fun l : Slot (m - K) n =>
      (measurable_pi_apply (keep (m := m) K l)).aemeasurable).1 (ind.precomp (keep_injective hK))
    rw [e, model]
    refine congrArg Measure.pi (funext fun l => ?_)
    have r : ratio a b (a * b) (keep (m := m) K l) = ratio a b (a * b) l := by
      rcases l with l | l | l <;> rfl
    have := (measurePreserving_eval (fun l : Slot m n => geo (ratio a b (a * b) l))
      (keep K l)).map_eq
    rw [r] at this
    exact this
  have c : (rest K : (Slot m n → ℕ) → Slot (m - K) n → ℕ) =
      (fun x (l : Slot (m - K) n) => x (keep K l)) ∘ sweep K := rfl
  rw [c, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _), sw.map_eq, sel]

/-! ### The exit as a bottom-first path -/

/-- A sum of the bottom and a growth from its last column are at most the bottom-first height. -/
theorem exit_le (y : Slot m n → ℕ) (k p q : ℕ) :
    ∑ i ∈ Finset.range (k + 1), y (bot i) + grow (shift k (cellsOf y)) (p + 1) q ≤
      height (noLeft y) (k + p + 1) q := by
  have bottom (p : ℕ) : height (noLeft y) p 0 = ∑ i ∈ Finset.range p, y (bot i) := by
    induction p with
    | zero => rw [height]; rfl
    | succ p ip => rw [height, ip, Finset.sum_range_succ]; rfl
  have base (p : ℕ) : ∑ i ∈ Finset.range (k + 1), y (bot i) + grow (shift k (cellsOf y)) (p + 1) 0 ≤
      height (noLeft y) (k + p + 1) 0 := by
    rw [grow_zero, bottom, add_zero]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have c (p q : ℕ) : shift k (cellsOf y) p q = cellsOf (noLeft y) (k + p) q := by
    rw [shift, add_comm p k]; rfl
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => exact base 0
    | succ q iq =>
      have e := height_step (noLeft y) (k + 0) q
      rw [grow_step, grow_left, c]
      omega
  | succ p ip =>
    induction q with
    | zero => exact base (p + 1)
    | succ q iq =>
      have e := height_step (noLeft y) (k + (p + 1)) q
      have a := ip (q + 1)
      rw [grow_step, c]
      rw [← add_assoc k p 1] at e iq ⊢
      omega

/-- A long exit is a bottom-first best path of the last columns. -/
lemma LongExit.rest_first {K : ℕ} (hK : K ≤ m) {x : Slot m n → ℕ} (h : LongExit K x) :
    height (noBot (rest K x)) (m - K + 1) (n + 1) ≤
      height (noLeft (rest K x)) (m - K + 1) (n + 1) := by
  obtain ⟨k, h1, h2, h3⟩ := h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  have a := height_rest hK x (m - K + 1) (n + 1) le_rfl le_rfl
  rw [show K + (m - K + 1) = m + 1 by omega] at a
  have b := exit_le (rest K x) j (m - K - j) (n + 1)
  rw [show j + (m - K - j) + 1 = m - K + 1 by omega] at b
  have g : grow (shift (K + j) (cellsOf x)) (m + 1 - (K + j)) (n + 1) =
      grow (shift j (cellsOf (rest K x))) (m - K - j + 1) (n + 1) := by
    rw [show m + 1 - (K + j) = m - K - j + 1 by omega]
    refine grow_congr (m := m - K - j) (n := n) (fun p q hp hq => ?_) _ _ le_rfl le_rfl
    rw [shift, shift, cellsOf, cellsOf, rest_cell hK x (by omega) hq]
    congr 2
    omega
  have s : ∑ i ∈ Finset.range (K + j + 1), x (bot i) =
      ∑ i ∈ Finset.range K, x (bot i) + ∑ i ∈ Finset.range (j + 1), rest K x (bot i) := by
    rw [add_assoc, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    exact (rest_bot hK x (by omega)).symm
  have t := height_max (rest K x) (m - K + 1) (n + 1)
  rw [g, s] at h3
  omega

/-- **The long exits.** With the larger ratio b' on the left, an exit from the bottom at a column
k ≥ K is at most as likely as a bottom-first best path of the stationary model on m - K columns. -/
theorem long_exit {a b b' : ℝ} {K : ℕ} (hK : K ≤ m) (ha : 0 < a ∧ a < 1) (hb : 0 < b)
    (bb : b ≤ b') (hb' : b' < 1) :
    model m n a b' (a * b) {x | LongExit K x} ≤
      model (m - K) n a b (a * b) {y | height (noBot y) (m - K + 1) (n + 1) ≤
        height (noLeft y) (m - K + 1) (n + 1)} := by
  have b1 : b < 1 := bb.trans_lt hb'
  have s0 : 0 < a * b := mul_pos ha.1 hb
  have s1 : a * b < 1 := by nlinarith [ha.1, ha.2]
  have rp {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (l : Slot m n) :
      0 < ratio a β (a * b) l ∧ ratio a β (a * b) l < 1 := by
    rcases l with l | l | l
    exacts [ha, ⟨h0, h1⟩, ⟨s0, s1⟩]
  calc model m n a b' (a * b) {x | LongExit K x}
      ≤ model m n a b (a * b) {x | LongExit K x} := by
        refine pi_couple (rp hb b1) (rp (hb.trans_le bb) hb') fun u h => ?_
        refine LongExit.of_left (fun l => ?_) (fun _ => rfl) (fun _ _ => rfl) h
        rcases l with l | l | l
        exacts [le_rfl, quant_mono hb bb hb' _, le_rfl]
    _ ≤ model m n a b (a * b) (rest K ⁻¹' {y | height (noBot y) (m - K + 1) (n + 1) ≤
          height (noLeft y) (m - K + 1) (n + 1)}) := measure_mono fun x h => h.rest_first hK
    _ = _ := by
        rw [← rest_law hK ha ⟨hb, b1⟩, Measure.map_apply (measurable_of_countable _)
          (to_countable _).measurableSet]

end TetrominoDeposition.Goe.GeoTail
