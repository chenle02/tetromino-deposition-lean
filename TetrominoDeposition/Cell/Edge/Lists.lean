/-
Le Chen. The edge chord, module 3: the maximum over index lists of bounded variation,
E:power-edge-lists. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.Edge.Sizes
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section

open Finset
open scoped Nat

namespace TetrominoDeposition.Cell.Edge

/-- Integer sequences of length l with absolute sum at most V. -/
def signedBall (l V : ℕ) : Finset (Fin l → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(V:ℤ)) V).filter fun s => ∑ m, |s m| ≤ V

lemma mem_signedBall {l V : ℕ} {s : Fin l → ℤ} :
    s ∈ signedBall l V ↔ (∀ m, s m ∈ Finset.Icc (-(V:ℤ)) V) ∧ ∑ m, |s m| ≤ V := by
  simp [signedBall, Fintype.mem_piFinset]

lemma mem_signedBall_of {l V : ℕ} {s : Fin l → ℤ} (h : ∑ m, |s m| ≤ V) :
    s ∈ signedBall l V := by
  refine mem_signedBall.mpr ⟨fun m => ?_, h⟩
  have hm : |s m| ≤ ∑ m, |s m| :=
    Finset.single_le_sum (f := fun m => |s m|) (fun _ _ => abs_nonneg _) (mem_univ m)
  have := abs_le.mp (hm.trans h)
  simp only [Finset.mem_Icc]; constructor <;> linarith [this.1, this.2]

/-- Each absolute value is taken by at most two integers. -/
lemma sum_natAbs_le (V : ℕ) (f : ℕ → ℕ) :
    ∑ s ∈ Finset.Icc (-(V:ℤ)) V, f s.natAbs ≤ 2 * ∑ m ∈ range (V + 1), f m := by
  have hmaps : ∀ s ∈ Finset.Icc (-(V:ℤ)) V, s.natAbs ∈ range (V + 1) := by
    intro s hs
    simp only [Finset.mem_Icc] at hs
    simp only [mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  have hfib : ((Finset.Icc (-(V:ℤ)) V).filter fun s => s.natAbs = m) ⊆ {(m:ℤ), -(m:ℤ)} := by
    intro s hs
    simp only [mem_filter] at hs
    simp only [mem_insert, mem_singleton]; omega
  calc ∑ s ∈ (Finset.Icc (-(V:ℤ)) V).filter (fun s => s.natAbs = m), f s.natAbs
      = ∑ s ∈ (Finset.Icc (-(V:ℤ)) V).filter (fun s => s.natAbs = m), f m :=
        Finset.sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]
    _ = _ * f m := by rw [sum_const, smul_eq_mul]
    _ ≤ 2 * f m := by
        gcongr
        exact (card_le_card hfib).trans (card_insert_le _ _)

/-- The hockey stick in the reflected form used below. -/
lemma sum_choose_reflect (V l : ℕ) :
    ∑ m ∈ range (V + 1), (V - m + l).choose l = (V + l + 1).choose (l + 1) := by
  rw [← Finset.sum_range_reflect]
  have h1 : ∑ j ∈ range (V + 1), (V - (V + 1 - 1 - j) + l).choose l =
      ∑ j ∈ range (V + 1), (l + j).choose l :=
    Finset.sum_congr rfl fun j hj => by
      simp only [mem_range] at hj; congr 1; omega
  have h3 : ∑ j ∈ range (V + 1), (l + j).choose l =
      ∑ n ∈ Finset.Ico l (V + 1 + l), n.choose l := by
    rw [Finset.sum_Ico_eq_sum_range, show V + 1 + l - l = V + 1 by omega]
  rw [h1, h3]
  have h2 : Finset.Ico l (V + 1 + l) = Finset.Icc l (V + l) := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [h2, Nat.sum_Icc_choose]

/-- Prepending one integer, with a fixed non-dependent type. -/
def consZ {l : ℕ} (a : ℤ) (s : Fin l → ℤ) : Fin (l + 1) → ℤ := Fin.cons a s

/-- Stars and bars with signs: at most 2^l C(V+l, l) sequences. -/
lemma card_signedBall (l V : ℕ) : (signedBall l V).card ≤ 2 ^ l * (V + l).choose l := by
  induction l generalizing V with
  | zero =>
    simp only [pow_zero, Nat.choose_zero_right, mul_one]
    calc (signedBall 0 V).card ≤ (Finset.univ : Finset (Fin 0 → ℤ)).card :=
          card_le_card (subset_univ _)
      _ = 1 := by simp
  | succ l ih =>
    have hsub : signedBall (l + 1) V ⊆ (Finset.Icc (-(V:ℤ)) V).biUnion fun s₀ =>
        (signedBall l (V - s₀.natAbs)).image (consZ s₀) := by
      intro s hs
      obtain ⟨hb, hsum⟩ := mem_signedBall.mp hs
      rw [Fin.sum_univ_succ] at hsum
      refine mem_biUnion.mpr ⟨s 0, hb 0, mem_image.mpr ⟨Fin.tail s, ?_, Fin.cons_self_tail s⟩⟩
      apply mem_signedBall_of
      have h0 : |s 0| ≤ V := by
        have := Finset.sum_nonneg (s := (univ : Finset (Fin l)))
          (f := fun i => |s i.succ|) fun _ _ => abs_nonneg _
        linarith
      have hc : (((V - (s 0).natAbs : ℕ)) : ℤ) = V - |s 0| := by
        have hn : (s 0).natAbs ≤ V := by zify; exact h0
        rw [Nat.cast_sub hn, Int.natCast_natAbs]
      rw [hc]; simp only [Fin.tail]; linarith
    calc (signedBall (l + 1) V).card
        ≤ ∑ s₀ ∈ Finset.Icc (-(V:ℤ)) V, ((signedBall l (V - s₀.natAbs)).image (consZ s₀)).card :=
          (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ s₀ ∈ Finset.Icc (-(V:ℤ)) V, 2 ^ l * (V - s₀.natAbs + l).choose l :=
          Finset.sum_le_sum fun s₀ _ => card_image_le.trans (ih _)
      _ ≤ 2 * ∑ m ∈ range (V + 1), 2 ^ l * (V - m + l).choose l :=
          sum_natAbs_le V fun m => 2 ^ l * (V - m + l).choose l
      _ = 2 ^ (l + 1) * (V + (l + 1)).choose (l + 1) := by
          rw [← Finset.mul_sum, sum_choose_reflect, pow_succ]; ring_nf

/-! ### Lists of bounded variation and their restrictions -/

/-- Extend a finite sequence by zero. -/
def ext {k : ℕ} (s : Fin k → ℤ) (i : ℕ) : ℤ := if h : i < k then s ⟨i, h⟩ else 0

/-- The list with increments s, starting from zero. -/
def listOf {k : ℕ} (s : Fin k → ℤ) (i : ℕ) : ℤ := ∑ m ∈ range i, ext s m

lemma listOf_zero {k : ℕ} (s : Fin k → ℤ) : listOf s 0 = 0 := by simp [listOf]

lemma listOf_sub {k : ℕ} (s : Fin k → ℤ) {a b : ℕ} (hab : a ≤ b) :
    listOf s b - listOf s a = ∑ i ∈ Finset.Ico a b, ext s i := by
  simp only [listOf]; rw [← Finset.sum_range_add_sum_Ico _ hab]; ring

lemma sum_abs_ext {k : ℕ} (s : Fin k → ℤ) : ∑ i ∈ range k, |ext s i| = ∑ m, |s m| := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => |ext s i|) k]
  exact Finset.sum_congr rfl fun m _ => by simp [ext, m.2]

/-- The previous time, with value zero before the first. -/
def prevT (t : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => t m

/-- Telescoping along nondecreasing times. -/
lemma tele {k : ℕ} (s : Fin k → ℤ) (t : ℕ → ℕ) :
    ∀ l : ℕ, (∀ m < l, prevT t m ≤ t m) →
      ∑ m ∈ range l, |listOf s (t m) - listOf s (prevT t m)| ≤
        ∑ i ∈ range (prevT t l), |ext s i|
  | 0, _ => by simp [prevT]
  | l + 1, h => by
    rw [Finset.sum_range_succ]
    have ih := tele s t l fun m hm => h m (by omega)
    have hl := h l (by omega)
    have hterm : |listOf s (t l) - listOf s (prevT t l)| ≤
        ∑ i ∈ Finset.Ico (prevT t l) (t l), |ext s i| := by
      rw [listOf_sub s hl]; exact Finset.abs_sum_le_sum_abs _ _
    show _ ≤ ∑ i ∈ range (t l), |ext s i|
    rw [← Finset.sum_range_add_sum_Ico _ hl]
    linarith

/-- Values of a list at l chosen times. -/
def restrict {l : ℕ} (t : Fin l → ℕ) (L : ℕ → ℤ) : Fin l → ℤ := fun m => L (t m)

/-- Successive differences, starting from zero. -/
def diffs {l : ℕ} (w : Fin l → ℤ) : Fin l → ℤ :=
  fun m => w m - (if h : m.val = 0 then 0 else w ⟨m.val - 1, by omega⟩)

lemma diffs_injective {l : ℕ} : Function.Injective (diffs (l := l)) := by
  intro w w' h
  have key : ∀ n (hn : n < l), w ⟨n, hn⟩ = w' ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro hn; have := congrFun h ⟨0, hn⟩; simpa [diffs] using this
    | succ n ih =>
      intro hn
      have := congrFun h ⟨n + 1, hn⟩
      simp only [diffs, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at this
      have := ih (by omega); linarith
  funext m; exact key m.val m.2

/-- The time sequence on ℕ. -/
def timesN {l : ℕ} (t : Fin l → ℕ) (m : ℕ) : ℕ := if h : m < l then t ⟨m, h⟩ else 0

lemma diffs_restrict_mem {k l V : ℕ} {s : Fin k → ℤ} (hs : s ∈ signedBall k V)
    (t : Fin l → ℕ) (hmono : Monotone t) (hk : ∀ m, t m < k) :
    diffs (restrict t (listOf s)) ∈ signedBall l V := by
  apply mem_signedBall_of
  have hfun : ∀ m : Fin l, |diffs (restrict t (listOf s)) m| =
      |listOf s (timesN t m) - listOf s (prevT (timesN t) m)| := by
    intro m
    rcases m with ⟨n, hn⟩
    cases n with
    | zero => simp [diffs, restrict, timesN, prevT, hn, listOf_zero]
    | succ n =>
      simp [diffs, restrict, timesN, prevT, hn, show n < l by omega]
  rw [Finset.sum_congr rfl fun m _ => hfun m,
    Fin.sum_univ_eq_sum_range (fun m => |listOf s (timesN t m) - listOf s (prevT (timesN t) m)|) l]
  have hpm : ∀ m < l, prevT (timesN t) m ≤ timesN t m := by
    intro m hm
    cases m with
    | zero => simp [prevT]
    | succ n =>
      simp only [prevT, timesN, show n < l by omega, hm, ↓reduceDIte]
      exact hmono (Fin.mk_le_mk.mpr (by omega))
  refine (tele s (timesN t) l hpm).trans ?_
  have hle : prevT (timesN t) l ≤ k := by
    cases l with
    | zero => simp [prevT]
    | succ n => simp only [prevT, timesN, show n < n + 1 by omega, ↓reduceDIte]; exact (hk _).le
  calc ∑ i ∈ range (prevT (timesN t) l), |ext s i| ≤ ∑ i ∈ range k, |ext s i| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun _ _ _ => abs_nonneg _
    _ = ∑ m, |s m| := sum_abs_ext s
    _ ≤ V := (mem_signedBall.mp hs).2

/-- The restrictions of the lists to l chosen times are at most 2^l C(V+l, l). -/
lemma card_restrictions {k l V : ℕ} (t : Fin l → ℕ) (hmono : Monotone t) (hk : ∀ m, t m < k) :
    ((signedBall k V).image fun s => restrict t (listOf s)).card ≤ 2 ^ l * (V + l).choose l := by
  refine (Finset.card_le_card_of_injOn diffs ?_ diffs_injective.injOn).trans (card_signedBall l V)
  intro w hw
  obtain ⟨s, hs, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hw)
  exact Finset.mem_coe.mpr (diffs_restrict_mem hs t hmono hk)

/-! ### The union bound over chosen times -/

section Union

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Row i of the weights, as a function of the box index. -/
def row (Z : ℕ → ℤ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℤ → ℝ := fun j => Z i j ω

/-- Number of intervals on which the list with increments s has weight above x. -/
def count (Z : ℕ → ℤ → Ω → ℝ) (x : ℝ) (k : ℕ) (s : Fin k → ℤ) (ω : Ω) : ℕ :=
  ((range k).filter fun i => x < Z i (listOf s i) ω).card

/-- A list masked outside S. -/
def mask (S : Finset ℕ) (L : ℕ → ℤ) : ℕ → ℤ := fun i => if i ∈ S then L i else 0

open scoped Classical in
lemma card_masks {k l V : ℕ} {S : Finset ℕ} (hS : S.card = l) (hSk : S ⊆ range k) :
    ((signedBall k V).image fun s => mask S (listOf s)).card ≤ 2 ^ l * (V + l).choose l := by
  classical
  set t := S.orderEmbOfFin hS
  have ht : ∀ x : S, t ((S.orderIsoOfFin hS).symm x) = x := fun x => by
    rw [← coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  let g : (Fin l → ℤ) → ℕ → ℤ := fun w i =>
    if h : i ∈ S then w ((S.orderIsoOfFin hS).symm ⟨i, h⟩) else 0
  have hsub : ((signedBall k V).image fun s => mask S (listOf s)) ⊆
      ((signedBall k V).image fun s => restrict t (listOf s)).image g := by
    intro u hu
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hu
    refine mem_image.mpr ⟨restrict t (listOf s), mem_image.mpr ⟨s, hs, rfl⟩, ?_⟩
    funext i
    by_cases h : i ∈ S
    · simp only [g, h, ↓reduceDIte, mask, ↓reduceIte, restrict]
      rw [ht ⟨i, h⟩]
    · simp [g, h, mask]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  exact card_restrictions t t.monotone fun m => mem_range.mp (hSk (S.orderEmbOfFin_mem hS m))

open scoped Classical in
/-- P(some list has at least l entries above x) ≤ C(k,l) 2^l C(V+l,l) τ^l. -/
theorem union_bound {Z : ℕ → ℤ → Ω → ℝ} (hind : iIndepFun (row Z) P)
    {x : ℝ} {τ : ℝ≥0∞}
    (hτ : ∀ i j, P {ω | x < Z i j ω} ≤ τ) (k V l : ℕ) :
    P {ω | ∃ s ∈ signedBall k V, l ≤ count Z x k s ω} ≤
      ((k.choose l * (2 ^ l * (V + l).choose l) : ℕ) : ℝ≥0∞) * τ ^ l := by
  classical
  let U : Finset ℕ → Finset (ℕ → ℤ) := fun S => (signedBall k V).image fun s => mask S (listOf s)
  let F : Finset ℕ → (ℕ → ℤ) → Set Ω := fun S u => ⋂ i ∈ S, {ω | x < Z i (u i) ω}
  have hsub : {ω | ∃ s ∈ signedBall k V, l ≤ count Z x k s ω} ⊆
      ⋃ S ∈ powersetCard l (range k), ⋃ u ∈ U S, F S u := by
    rintro ω ⟨s, hs, hl⟩
    obtain ⟨S, hSA, hSc⟩ := Finset.exists_subset_card_eq hl
    have hSk : S ⊆ range k := hSA.trans (filter_subset _ _)
    simp only [Set.mem_iUnion]
    refine ⟨S, mem_powersetCard.mpr ⟨hSk, hSc⟩, mask S (listOf s),
      mem_image.mpr ⟨s, hs, rfl⟩, ?_⟩
    simp only [F, Set.mem_iInter]
    intro i hi
    simp only [mask, hi, ↓reduceIte]
    exact (mem_filter.mp (hSA hi)).2
  have hF : ∀ S ∈ powersetCard l (range k), ∀ u, P (F S u) ≤ τ ^ l := by
    intro S hS u
    have hS' := mem_powersetCard.mp hS
    have hset : ∀ i, i ∈ S → MeasurableSet[(MeasurableSpace.pi).comap (row Z i)]
        {ω | x < Z i (u i) ω} := fun i _ =>
      ⟨{g : ℤ → ℝ | x < g (u i)}, measurableSet_lt measurable_const (measurable_pi_apply _), rfl⟩
    calc P (F S u) = ∏ i ∈ S, P {ω | x < Z i (u i) ω} := hind.meas_biInter hset
      _ ≤ τ ^ S.card := Finset.prod_le_pow_card _ _ _ fun i _ => hτ i (u i)
      _ = τ ^ l := by rw [hS'.2]
  calc P {ω | ∃ s ∈ signedBall k V, l ≤ count Z x k s ω}
      ≤ P (⋃ S ∈ powersetCard l (range k), ⋃ u ∈ U S, F S u) := measure_mono hsub
    _ ≤ ∑ S ∈ powersetCard l (range k), P (⋃ u ∈ U S, F S u) := measure_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ powersetCard l (range k), ∑ u ∈ U S, P (F S u) :=
        Finset.sum_le_sum fun S _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ powersetCard l (range k), ((2 ^ l * (V + l).choose l : ℕ) : ℝ≥0∞) * τ ^ l := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hS' := mem_powersetCard.mp hS
        calc ∑ u ∈ U S, P (F S u) ≤ ∑ _u ∈ U S, τ ^ l := Finset.sum_le_sum fun u _ => hF S hS u
          _ = (U S).card * τ ^ l := by rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := by gcongr; exact_mod_cast card_masks hS'.2 hS'.1
    _ = _ := by
        rw [sum_const, card_powersetCard, card_range, nsmul_eq_mul]; push_cast; ring

end Union

/-! ### The size of the union bound -/

lemma inv_factorial_le (l : ℕ) (hl : 0 < l) :
    (1:ℝ) / l ! ≤ Real.exp 1 ^ l / (l:ℝ) ^ l := by
  have h := Real.pow_div_factorial_le_exp (l:ℝ) (Nat.cast_nonneg l) l
  rw [Real.exp_one_pow]
  have hf : (0:ℝ) < l ! := by exact_mod_cast Nat.factorial_pos l
  have hp : (0:ℝ) < (l:ℝ) ^ l := by positivity
  rw [div_le_div_iff₀ hf hp, one_mul]
  rw [div_le_iff₀ hf] at h
  linarith

/-- C(k,l) 2^l C(V+l,l) ≤ (2e²(c+1) k²/l²)^l when V ≤ ck and 1 ≤ l ≤ k. -/
lemma comb_bound {k l V c : ℕ} (hV : V ≤ c * k) (hl : 0 < l) (hlk : l ≤ k) :
    ((k.choose l * (2 ^ l * (V + l).choose l) : ℕ) : ℝ) ≤
      (2 * Real.exp 1 ^ 2 * (c + 1) * (k:ℝ) ^ 2 / (l:ℝ) ^ 2) ^ l := by
  have hVl : ((V + l : ℕ) : ℝ) ≤ (c + 1) * k := by
    have : V + l ≤ (c + 1) * k := by nlinarith
    exact_mod_cast this
  have hi := inv_factorial_le l hl
  have hk1 : (k.choose l : ℝ) ≤ (k:ℝ) ^ l * (1 / l !) := by
    rw [mul_one_div]; exact_mod_cast Nat.choose_le_pow_div l k
  have hk2 : ((V + l).choose l : ℝ) ≤ ((V + l : ℕ) : ℝ) ^ l * (1 / l !) := by
    rw [mul_one_div]; exact_mod_cast Nat.choose_le_pow_div l (V + l)
  have hlpos : (0:ℝ) < l := by exact_mod_cast hl
  push_cast
  calc (k.choose l : ℝ) * (2 ^ l * ((V + l).choose l : ℝ))
      ≤ ((k:ℝ) ^ l * (1 / l !)) * (2 ^ l * (((V + l : ℕ) : ℝ) ^ l * (1 / l !))) := by
        gcongr
    _ ≤ ((k:ℝ) ^ l * (Real.exp 1 ^ l / (l:ℝ) ^ l)) *
          (2 ^ l * ((((c:ℝ) + 1) * k) ^ l * (Real.exp 1 ^ l / (l:ℝ) ^ l))) := by
        gcongr
    _ = _ := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        field_simp
        ring

/-- Σ_{l=1}^k min(1, (w/l)^{2l}) ≤ 3w. -/
lemma sum_min_le {w : ℝ} (hw : 0 ≤ w) (k : ℕ) :
    ∑ l ∈ Finset.Icc 1 k, min 1 ((w / l) ^ (2 * l)) ≤ 3 * w := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun l : ℕ => (l:ℝ) ≤ 2 * w)]
  have h1 : ∑ l ∈ (Finset.Icc 1 k).filter (fun l : ℕ => (l:ℝ) ≤ 2 * w),
      min 1 ((w / l) ^ (2 * l)) ≤ 2 * w := by
    calc _ ≤ ∑ _l ∈ (Finset.Icc 1 k).filter (fun l : ℕ => (l:ℝ) ≤ 2 * w), (1:ℝ) :=
          Finset.sum_le_sum fun l _ => min_le_left _ _
      _ = ((Finset.Icc 1 k).filter (fun l : ℕ => (l:ℝ) ≤ 2 * w)).card := by simp
      _ ≤ (Finset.Icc 1 ⌊2 * w⌋₊).card := by
          gcongr
          intro l hl
          simp only [mem_filter, Finset.mem_Icc] at hl ⊢
          exact ⟨hl.1.1, Nat.le_floor hl.2⟩
      _ ≤ 2 * w := by
          simp only [Nat.card_Icc, Nat.add_sub_cancel]
          exact Nat.floor_le (by positivity)
  have hterm : ∀ l : ℕ, 1 ≤ l → 2 * w < l →
      min 1 ((w / l) ^ (2 * l)) ≤ 2 * w * (1/4) ^ l := by
    intro l hl hlw
    have hlpos : (0:ℝ) < l := by exact_mod_cast hl
    set r := w / l
    have hr0 : 0 ≤ r := div_nonneg hw hlpos.le
    have hr1 : r < 1/2 := by rw [div_lt_iff₀ hlpos]; linarith
    have hrw : r ≤ w := div_le_self hw (by exact_mod_cast hl)
    have hr2 : r ^ 2 ≤ 1/4 := by nlinarith
    refine (min_le_right _ _).trans ?_
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    calc r ^ (2 * (j + 1)) = r ^ 2 * (r ^ 2) ^ j := by ring
      _ ≤ r ^ 2 * (1/4) ^ j := by gcongr
      _ ≤ (w / 2) * (1/4) ^ j := by gcongr; nlinarith
      _ = 2 * w * (1/4) ^ (j + 1) := by ring
  have h2 : ∑ l ∈ (Finset.Icc 1 k).filter (fun l : ℕ => ¬ (l:ℝ) ≤ 2 * w),
      min 1 ((w / l) ^ (2 * l)) ≤ w := by
    calc _ ≤ ∑ l ∈ (Finset.Icc 1 k).filter (fun l : ℕ => ¬ (l:ℝ) ≤ 2 * w),
          2 * w * (1/4:ℝ) ^ l := Finset.sum_le_sum fun l hl => by
            simp only [mem_filter, Finset.mem_Icc, not_le] at hl
            exact hterm l hl.1.1 hl.2
      _ ≤ ∑ l ∈ Finset.Ico 1 (k + 1), 2 * w * (1/4:ℝ) ^ l := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro l hl
          simp only [mem_filter, Finset.mem_Icc] at hl
          simp only [Finset.mem_Ico]; omega
      _ = 2 * w * ∑ l ∈ Finset.Ico 1 (k + 1), (1/4:ℝ) ^ l := by rw [Finset.mul_sum]
      _ ≤ 2 * w * ((1/4:ℝ) ^ 1 / (1 - 1/4)) := by
          gcongr; exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
      _ ≤ w := by nlinarith
  linarith

/-! ### The expected maximal count -/

section Expect

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The largest count over all lists. -/
def maxCount (Z : ℕ → ℤ → Ω → ℝ) (x : ℝ) (k V : ℕ) (ω : Ω) : ℕ :=
  (signedBall k V).sup fun s => count Z x k s ω

omit [MeasurableSpace Ω] in
lemma count_le (Z : ℕ → ℤ → Ω → ℝ) (x : ℝ) (k : ℕ) (s : Fin k → ℤ) (ω : Ω) :
    count Z x k s ω ≤ k :=
  (card_filter_le _ _).trans (card_range k).le

omit [MeasurableSpace Ω] in
lemma maxCount_le (Z : ℕ → ℤ → Ω → ℝ) (x : ℝ) (k V : ℕ) (ω : Ω) : maxCount Z x k V ω ≤ k :=
  Finset.sup_le fun s _ => count_le Z x k s ω

omit [MeasurableSpace Ω] in
lemma le_maxCount_iff {Z : ℕ → ℤ → Ω → ℝ} {x : ℝ} {k V l : ℕ} (hl : 0 < l) (ω : Ω) :
    l ≤ maxCount Z x k V ω ↔ ∃ s ∈ signedBall k V, l ≤ count Z x k s ω :=
  Finset.le_sup_iff hl

lemma measurableSet_count {Z : ℕ → ℤ → Ω → ℝ} (hmeas : ∀ i j, Measurable (Z i j))
    (x : ℝ) (k V l : ℕ) : MeasurableSet {ω | ∃ s ∈ signedBall k V, l ≤ count Z x k s ω} := by
  have hc : ∀ s : Fin k → ℤ, Measurable fun ω => count Z x k s ω := by
    intro s
    have : (fun ω => count Z x k s ω) =
        fun ω => ∑ i ∈ range k, if x < Z i (listOf s i) ω then 1 else 0 := by
      funext ω; simp only [count, Finset.card_filter]
    rw [this]
    exact Finset.measurable_sum _ fun i _ =>
      Measurable.ite (measurableSet_lt measurable_const (hmeas _ _)) measurable_const
        measurable_const
  have : {ω | ∃ s ∈ signedBall k V, l ≤ count Z x k s ω} =
      ⋃ s ∈ signedBall k V, {ω | l ≤ count Z x k s ω} := by ext ω; simp
  rw [this]
  exact Finset.measurableSet_biUnion _ fun s _ => measurableSet_le measurable_const (hc s)

/-- E[max count] = Σ_{l=1}^k P(max count ≥ l). -/
theorem lintegral_maxCount {Z : ℕ → ℤ → Ω → ℝ} (hmeas : ∀ i j, Measurable (Z i j))
    (x : ℝ) (k V : ℕ) :
    ∫⁻ ω, (maxCount Z x k V ω : ℝ≥0∞) ∂P =
      ∑ l ∈ Finset.Icc 1 k, P {ω | ∃ s ∈ signedBall k V, l ≤ count Z x k s ω} := by
  classical
  have hpt : ∀ ω, (maxCount Z x k V ω : ℝ≥0∞) = ∑ l ∈ Finset.Icc 1 k,
      Set.indicator {ω | ∃ s ∈ signedBall k V, l ≤ count Z x k s ω} 1 ω := by
    intro ω
    have hle := maxCount_le Z x k V ω
    have hfilter : (Finset.Icc 1 k).filter (fun l => l ≤ maxCount Z x k V ω) =
        Finset.Icc 1 (maxCount Z x k V ω) := by
      ext l; simp only [mem_filter, Finset.mem_Icc]; omega
    calc (maxCount Z x k V ω : ℝ≥0∞)
        = (((Finset.Icc 1 k).filter (fun l => l ≤ maxCount Z x k V ω)).card : ℝ≥0∞) := by
          rw [hfilter, Nat.card_Icc, Nat.add_sub_cancel]
      _ = ∑ l ∈ Finset.Icc 1 k, if l ≤ maxCount Z x k V ω then (1:ℝ≥0∞) else 0 := by
          rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
      _ = _ := Finset.sum_congr rfl fun l hl => by
          have hl1 : 0 < l := (Finset.mem_Icc.mp hl).1
          simp only [Set.indicator, Pi.one_apply]
          exact if_congr (le_maxCount_iff hl1 ω) rfl rfl
  simp_rw [hpt]
  rw [lintegral_finsetSum _ fun l _ => (measurable_one.indicator
    (measurableSet_count hmeas x k V l))]
  exact Finset.sum_congr rfl fun l _ =>
    lintegral_indicator_one (measurableSet_count hmeas x k V l)

/-- The constant a with a² = 2e²(c+1). -/
def listConst (c : ℕ) : ℝ := Real.sqrt (2 * Real.exp 1 ^ 2 * (c + 1))

lemma listConst_sq (c : ℕ) : listConst c ^ 2 = 2 * Real.exp 1 ^ 2 * (c + 1) :=
  Real.sq_sqrt (by positivity)

lemma listConst_nonneg (c : ℕ) : 0 ≤ listConst c := Real.sqrt_nonneg _

/-- E[max count] ≤ 3 a k y when P(Z > x) ≤ y² and V ≤ c k (E:power-edge-lists, count). -/
theorem lintegral_maxCount_le [IsProbabilityMeasure P] {Z : ℕ → ℤ → Ω → ℝ}
    (hind : iIndepFun (row Z) P) (hmeas : ∀ i j, Measurable (Z i j)) {x y : ℝ} (hy : 0 ≤ y)
    (hτ : ∀ i j, P {ω | x < Z i j ω} ≤ ENNReal.ofReal (y ^ 2)) {k V c : ℕ} (hV : V ≤ c * k) :
    ∫⁻ ω, (maxCount Z x k V ω : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal (3 * (listConst c * k * y)) := by
  rw [lintegral_maxCount hmeas]
  set w := listConst c * k * y
  have hw : 0 ≤ w := by have := listConst_nonneg c; positivity
  have hterm : ∀ l ∈ Finset.Icc 1 k, P {ω | ∃ s ∈ signedBall k V, l ≤ count Z x k s ω} ≤
      ENNReal.ofReal (min 1 ((w / l) ^ (2 * l))) := by
    intro l hl
    obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.mp hl
    have hlpos : (0:ℝ) < l := by exact_mod_cast hl1
    have hu := union_bound hind hτ k V l
    have hcomb := comb_bound hV hl1 hlk
    have hreal : ((k.choose l * (2 ^ l * (V + l).choose l) : ℕ) : ℝ) * (y ^ 2) ^ l ≤
        (w / l) ^ (2 * l) := by
      calc _ ≤ (2 * Real.exp 1 ^ 2 * (c + 1) * (k:ℝ) ^ 2 / (l:ℝ) ^ 2) ^ l * (y ^ 2) ^ l := by
            gcongr
        _ = (w / l) ^ (2 * l) := by
            rw [← listConst_sq, ← mul_pow, pow_mul]
            congr 1
            simp only [w]; field_simp
    have h2 : P {ω | ∃ s ∈ signedBall k V, l ≤ count Z x k s ω} ≤
        ENNReal.ofReal ((w / l) ^ (2 * l)) := by
      refine hu.trans ?_
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hreal
    rcases le_total 1 ((w / l) ^ (2 * l)) with h | h
    · rw [min_eq_left h, ENNReal.ofReal_one]; exact prob_le_one
    · rw [min_eq_right h]; exact h2
  calc ∑ l ∈ Finset.Icc 1 k, P {ω | ∃ s ∈ signedBall k V, l ≤ count Z x k s ω}
      ≤ ∑ l ∈ Finset.Icc 1 k, ENNReal.ofReal (min 1 ((w / l) ^ (2 * l))) :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (∑ l ∈ Finset.Icc 1 k, min 1 ((w / l) ^ (2 * l))) :=
        (ENNReal.ofReal_sum_of_nonneg fun l _ => le_min zero_le_one (by positivity)).symm
    _ ≤ ENNReal.ofReal (3 * w) := ENNReal.ofReal_le_ofReal (sum_min_le hw k)

end Expect

/-! ### E:power-edge-lists -/

section Max

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma zero_mem_signedBall (k V : ℕ) : (fun _ => (0:ℤ)) ∈ signedBall k V :=
  mem_signedBall_of (by simp)

/-- The largest sum of weights along a list. -/
def maxSum (Z : ℕ → ℤ → Ω → ℝ) (k V : ℕ) (ω : Ω) : ℝ :=
  (signedBall k V).sup' ⟨_, zero_mem_signedBall k V⟩ fun s => ∑ i ∈ range k, Z i (listOf s i) ω

/-- Dyadic layer cake: z ≤ b + Σ_n b 2^{n+1} 1{b 2^n < z}. -/
lemma layer {z b : ℝ} (hb : 0 < b) :
    ENNReal.ofReal z ≤ ENNReal.ofReal b +
      ∑' n : ℕ, if b * 2 ^ n < z then ENNReal.ofReal (b * 2 ^ (n + 1)) else 0 := by
  classical
  rcases le_or_gt z b with h | h
  · exact (ENNReal.ofReal_le_ofReal h).trans le_self_add
  · have hex : ∃ n : ℕ, z ≤ b * 2 ^ (n + 1) := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (z / b) (by norm_num : (1:ℝ) < 2)
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ hb] at hn
      have : b * 2 ^ n ≤ b * 2 ^ (n + 1) := by gcongr <;> norm_num
      linarith
    set n₀ := Nat.find hex
    have hz : z ≤ b * 2 ^ (n₀ + 1) := Nat.find_spec hex
    have hlt : b * 2 ^ n₀ < z := by
      rcases Nat.eq_zero_or_pos n₀ with h0 | h0
      · rw [h0, pow_zero, mul_one]; exact h
      · have := Nat.find_min hex (show n₀ - 1 < n₀ by omega)
        rw [not_le, show n₀ - 1 + 1 = n₀ by omega] at this; exact this
    calc ENNReal.ofReal z ≤ ENNReal.ofReal (b * 2 ^ (n₀ + 1)) := ENNReal.ofReal_le_ofReal hz
      _ = if b * 2 ^ n₀ < z then ENNReal.ofReal (b * 2 ^ (n₀ + 1)) else 0 := by
          simp only [hlt, ↓reduceIte]
      _ ≤ ∑' n : ℕ, if b * 2 ^ n < z then ENNReal.ofReal (b * 2 ^ (n + 1)) else 0 :=
          le_tsum (f := fun n : ℕ => if b * 2 ^ n < z then ENNReal.ofReal (b * 2 ^ (n + 1)) else 0)
            n₀
      _ ≤ _ := le_add_self

lemma measurable_maxCount {Z : ℕ → ℤ → Ω → ℝ} (hmeas : ∀ i j, Measurable (Z i j))
    (x : ℝ) (k V : ℕ) : Measurable (maxCount Z x k V) := by
  refine measurable_to_countable' fun n => ?_
  have hset : ∀ l, MeasurableSet {ω | l ≤ maxCount Z x k V ω} := by
    intro l
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    · have : {ω | l ≤ maxCount Z x k V ω} =
          {ω | ∃ s ∈ signedBall k V, l ≤ count Z x k s ω} := by
        ext ω; exact le_maxCount_iff hl ω
      rw [this]; exact measurableSet_count hmeas x k V l
  have : maxCount Z x k V ⁻¹' {n} =
      {ω | n ≤ maxCount Z x k V ω} \ {ω | n + 1 ≤ maxCount Z x k V ω} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff]
    simp only [Set.mem_ofPred_eq]; omega
  rw [this]; exact (hset n).diff (hset (n + 1))

omit [MeasurableSpace Ω] in
/-- The sum along one list is bounded by the counts at dyadic levels. -/
lemma sum_le_counts {Z : ℕ → ℤ → Ω → ℝ} (hZ0 : ∀ i j ω, 0 ≤ Z i j ω) {b : ℝ} (hb : 0 < b)
    (k V : ℕ) (s : Fin k → ℤ) (hs : s ∈ signedBall k V) (ω : Ω) :
    ENNReal.ofReal (∑ i ∈ range k, Z i (listOf s i) ω) ≤ ENNReal.ofReal (k * b) +
      ∑' n : ℕ, ENNReal.ofReal (b * 2 ^ (n + 1)) * (maxCount Z (b * 2 ^ n) k V ω : ℝ≥0∞) := by
  classical
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hZ0 _ _ _]
  calc ∑ i ∈ range k, ENNReal.ofReal (Z i (listOf s i) ω)
      ≤ ∑ i ∈ range k, (ENNReal.ofReal b + ∑' n : ℕ,
          if b * 2 ^ n < Z i (listOf s i) ω then ENNReal.ofReal (b * 2 ^ (n + 1)) else 0) :=
        Finset.sum_le_sum fun i _ => layer hb
    _ = ENNReal.ofReal (k * b) + ∑' n : ℕ, ∑ i ∈ range k,
          if b * 2 ^ n < Z i (listOf s i) ω then ENNReal.ofReal (b * 2 ^ (n + 1)) else 0 := by
        rw [Finset.sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
          Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    _ ≤ _ := by
        gcongr with n
        rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        gcongr
        exact_mod_cast Finset.le_sup (f := fun s => count Z (b * 2 ^ n) k s ω) hs

/-- E:power-edge-lists: E max over lists of Σ_i Z_{i, j_i} ≤ C b k, for independent rows,
nonnegative weights with tails (b/x)^{2q}, q ≥ 2, and variation V ≤ c k. -/
theorem lists_max [IsProbabilityMeasure P] {Z : ℕ → ℤ → Ω → ℝ}
    (hind : iIndepFun (row Z) P) (hmeas : ∀ i j, Measurable (Z i j))
    (hZ0 : ∀ i j ω, 0 ≤ Z i j ω) {q : ℕ} (hq : 2 ≤ q) {b : ℝ} (hb : 0 < b)
    (htail : ∀ x : ℝ, 0 < x → ∀ i j, P {ω | x < Z i j ω} ≤ ENNReal.ofReal ((b / x) ^ (2 * q)))
    {k V c : ℕ} (hV : V ≤ c * k) :
    ∫⁻ ω, ENNReal.ofReal (maxSum Z k V ω) ∂P ≤
      ENNReal.ofReal ((1 + 12 * listConst c) * b * k) := by
  set a := listConst c
  have ha := listConst_nonneg c
  have hpt : ∀ ω, ENNReal.ofReal (maxSum Z k V ω) ≤ ENNReal.ofReal (k * b) +
      ∑' n : ℕ, ENNReal.ofReal (b * 2 ^ (n + 1)) * (maxCount Z (b * 2 ^ n) k V ω : ℝ≥0∞) := by
    intro ω
    obtain ⟨s, hs, he⟩ := Finset.exists_mem_eq_sup' ⟨_, zero_mem_signedBall k V⟩
      (fun s => ∑ i ∈ range k, Z i (listOf s i) ω)
    simp only [maxSum, he]
    exact sum_le_counts hZ0 hb k V s hs ω
  have hlev : ∀ n : ℕ, ∫⁻ ω, (maxCount Z (b * 2 ^ n) k V ω : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal (3 * (a * k * ((1/2:ℝ) ^ (n * q)))) := by
    intro n
    refine lintegral_maxCount_le hind hmeas (by positivity) (fun i j => ?_) hV
    refine (htail _ (by positivity) i j).trans (le_of_eq ?_)
    congr 1
    rw [← pow_mul, show b / (b * 2 ^ n) = (1/2:ℝ) ^ n by rw [div_pow, one_pow]; field_simp,
      ← pow_mul]
    ring_nf
  have hgeo : ∀ n : ℕ, b * 2 ^ (n + 1) * (3 * (a * k * ((1/2:ℝ) ^ (n * q)))) ≤
      6 * a * b * k * (1/2:ℝ) ^ n := by
    intro n
    have h1 : (2:ℝ) ^ n * (1/2:ℝ) ^ (n * q) ≤ (1/2:ℝ) ^ n := by
      have : (1/2:ℝ) ^ (n * q) ≤ (1/2:ℝ) ^ (n * 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left n hq)
      calc (2:ℝ) ^ n * (1/2:ℝ) ^ (n * q) ≤ (2:ℝ) ^ n * (1/2:ℝ) ^ (n * 2) := by gcongr
        _ = (1/2:ℝ) ^ n := by
            have h2 : (2:ℝ) ^ n * (1/2:ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
            calc (2:ℝ) ^ n * (1/2:ℝ) ^ (n * 2) = (2 ^ n * (1/2:ℝ) ^ n) * (1/2:ℝ) ^ n := by ring
              _ = _ := by rw [h2, one_mul]
    have hk : (0:ℝ) ≤ 6 * a * b * k := by positivity
    calc b * 2 ^ (n + 1) * (3 * (a * k * ((1/2:ℝ) ^ (n * q))))
        = 6 * a * b * k * ((2:ℝ) ^ n * (1/2:ℝ) ^ (n * q)) := by ring
      _ ≤ _ := by gcongr
  have hcm : ∀ n : ℕ, Measurable fun ω => (maxCount Z (b * 2 ^ n) k V ω : ℝ≥0∞) := fun n =>
    (measurable_from_nat (f := fun m : ℕ => (m : ℝ≥0∞))).comp (measurable_maxCount hmeas _ k V)
  calc ∫⁻ ω, ENNReal.ofReal (maxSum Z k V ω) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (k * b) + ∑' n : ℕ, ENNReal.ofReal (b * 2 ^ (n + 1)) *
          (maxCount Z (b * 2 ^ n) k V ω : ℝ≥0∞)) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (k * b) + ∑' n : ℕ, ENNReal.ofReal (b * 2 ^ (n + 1)) *
          ∫⁻ ω, (maxCount Z (b * 2 ^ n) k V ω : ℝ≥0∞) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_tsum fun n =>
            (((hcm n)).const_mul _).aemeasurable]
        simp only [measure_univ, mul_one]
        congr 1
        exact tsum_congr fun n => lintegral_const_mul _ (hcm n)
    _ ≤ ENNReal.ofReal (k * b) + ∑' n : ℕ, ENNReal.ofReal (6 * a * b * k * (1/2:ℝ) ^ n) := by
        gcongr with n
        calc ENNReal.ofReal (b * 2 ^ (n + 1)) * ∫⁻ ω, (maxCount Z (b * 2 ^ n) k V ω : ℝ≥0∞) ∂P
            ≤ ENNReal.ofReal (b * 2 ^ (n + 1)) *
                ENNReal.ofReal (3 * (a * k * ((1/2:ℝ) ^ (n * q)))) := by gcongr; exact hlev n
          _ = ENNReal.ofReal (b * 2 ^ (n + 1) * (3 * (a * k * ((1/2:ℝ) ^ (n * q))))) :=
              (ENNReal.ofReal_mul (by positivity)).symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal (hgeo n)
    _ = ENNReal.ofReal (k * b) + ENNReal.ofReal (12 * a * b * k) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          ((summable_geometric_two).mul_left _), tsum_mul_left, tsum_geometric_two]
        ring_nf
    _ = ENNReal.ofReal ((1 + 12 * a) * b * k) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end Max

end TetrominoDeposition.Cell.Edge
