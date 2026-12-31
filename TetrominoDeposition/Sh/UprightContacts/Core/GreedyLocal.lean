/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ GreedyLocal, Greedy,
GreedyScales, GreedyBoxes, GreedyList.
-/
module

public import TetrominoDeposition.Cell.BoxRedraw
public import TetrominoDeposition.Cell.LocalTests
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TetrominoDeposition.Sh.UprightContacts.LocalTests
public import TetrominoDeposition.Cell.SlabList
public import Mathlib.Data.Nat.Log
public import TetrominoDeposition.Cell.SlabRegionNumbers

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical
open Cell (ClockField Bits fieldOf)
open Cell.BoxRedraw (strip)
open Cell.SpatialTest (IsLocal)

/-- Index p increases in backward age. Physical time saturates at zero. -/
def blockEnd (s₀ ℓ : Time) (p : ℕ) : Time := s₀ - (p : Time) * ℓ

lemma blockEnd_anti (s₀ ℓ : Time) : Antitone (blockEnd s₀ ℓ) := by
  intro p q hpq
  exact tsub_le_tsub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hpq) bot_le) s₀

/-- Every slab from p through m-1 has a failure at some level j ≤ J. -/
def allBad (E : ℕ → ℕ → Set ClockField) (m J p : ℕ) : Set ClockField :=
  {x | ∀ q : ℕ, p ≤ q → q < m → ∃ j ≤ J, x ∈ E q j}

variable {B : Set ℤ} {s₀ ℓ : Time} {m J L : ℕ} {E : ℕ → ℕ → Set ClockField}

/-- Even a final test extending below slab m stays inside the enlarged
window of (L+1)m slabs. No constraint on the spatial set B is needed. -/
lemma allBad_local (p : ℕ) (hJ : 2 ^ J ≤ m)
    (hE : ∀ q < m, ∀ j ≤ J, IsLocal
      (strip B (blockEnd s₀ ℓ (q + L * 2^j)) (blockEnd s₀ ℓ q)) (E q j)) :
    IsLocal (strip B (blockEnd s₀ ℓ ((L+1)*m)) (blockEnd s₀ ℓ p)) (allBad E m J p) := by
  let I := {q : ℕ // p ≤ q ∧ q < m}
  let F := fun q : I => ⋃ j : Fin (J+1), E q.1 j.1
  have one (q : I) : IsLocal
      (strip B (blockEnd s₀ ℓ ((L+1)*m)) (blockEnd s₀ ℓ p)) (F q) := by
    refine IsLocal.iUnion fun j : Fin (J+1) => ?_
    have hj : j.val ≤ J := Nat.le_of_lt_succ j.isLt
    have hp : 2 ^ j.val ≤ m := (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans hJ
    have hi : q.val + L * 2^j.val ≤ (L+1)*m := by
      rw [add_mul,one_mul,add_comm (L*m)]
      exact Nat.add_le_add q.property.2.le (Nat.mul_le_mul_left L hp)
    refine (hE q.val q.property.2 j.val hj).mono ?_
    intro z r hr
    exact ⟨hr.1,(blockEnd_anti s₀ ℓ hi).trans_lt hr.2.1,
      hr.2.2.trans (blockEnd_anti s₀ ℓ q.property.1)⟩
  choose D mD hD using one
  refine ⟨⋂ q, D q,MeasurableSet.iInter mD,?_⟩
  rw [preimage_iInter]
  ext x
  constructor
  · intro hx
    refine mem_iInter.mpr fun q => ?_
    rw [← hD q]
    obtain ⟨j,hj,he⟩ := hx q.val q.property.1 q.property.2
    exact mem_iUnion.mpr ⟨⟨j,Nat.lt_succ_of_le hj⟩,he⟩
  · intro hx q hpq hqm
    let r : I := ⟨q,hpq,hqm⟩
    have hr := mem_iInter.mp hx r
    rw [← hD r] at hr
    obtain ⟨j,hj⟩ := mem_iUnion.mp hr
    exact ⟨j.val,Nat.le_of_lt_succ j.isLt,hj⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

/-- Keep the first failed test and discard every slab whose observations
could overlap it. For each fixed j the two retained events are independent:
the common boundary belongs only to the remaining time window. -/
lemma allBad_step (hc : MarkedClocks α P N M) (hJ : 2 ^ J ≤ m)
    (hE : ∀ q < m, ∀ j ≤ J, IsLocal
      (strip B (blockEnd s₀ ℓ (q + L * 2^j)) (blockEnd s₀ ℓ q)) (E q j))
    {p : ℕ} (hp : p < m) :
    P {ω | fieldOf (N ω) (M ω) ∈ allBad E m J p} ≤
      ∑ j ∈ Finset.range (J+1), P {ω | fieldOf (N ω) (M ω) ∈ E p j} *
        P {ω | fieldOf (N ω) (M ω) ∈ allBad E m J (p + L * 2^j)} := by
  let G := fun j : ℕ => {ω | fieldOf (N ω) (M ω) ∈ E p j ∧
    fieldOf (N ω) (M ω) ∈ allBad E m J (p + L * 2^j)}
  have sub : {ω | fieldOf (N ω) (M ω) ∈ allBad E m J p} ⊆
      ⋃ j ∈ Finset.range (J+1), G j := by
    intro ω hω
    obtain ⟨j,hj,he⟩ := hω p le_rfl hp
    refine mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),he,?_⟩
    intro q hq hqm
    exact hω q ((Nat.le_add_right p _).trans hq) hqm
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ G).trans
    (le_of_eq (Finset.sum_congr rfl ?_)))
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  obtain ⟨U,hU,eU⟩ := hE p hp j hj'
  obtain ⟨V,hV,eV⟩ := allBad_local (p + L * 2^j) hJ hE
  let cut := blockEnd s₀ ℓ (p + L * 2^j)
  have hd : ∀ z, Disjoint (strip B cut (blockEnd s₀ ℓ p) z)
      (strip B (blockEnd s₀ ℓ ((L+1)*m)) cut z) :=
    fun _ => Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2.1.not_ge h₂.2.2
  unfold G
  rw [eU,eV]
  exact (Cell.region_pair hc _ _ hd).measure_inter_preimage_eq_mul U V hU hV

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical
open Cell (ClockField Bits fieldOf)
open Cell.BoxRedraw (strip)
open Cell.SpatialTest (IsLocal)

/-- Keep m − p as a real difference. After overshooting m the remaining
factor can exceed one, so the same identity pays for the last skip. -/
private lemma skip_product (a : ℝ) (m J p r : ℕ) :
    ENNReal.ofReal (Real.exp (-a * ((r : ℝ) / m)) / ((J : ℝ) + 1)) *
      ENNReal.ofReal (Real.exp (-a * (((m : ℝ) - ((p + r : ℕ) : ℝ)) / m))) =
    ENNReal.ofReal (Real.exp (-a * (((m : ℝ) - p) / m)) / ((J : ℝ) + 1)) := by
  have he : -a * ((r : ℝ) / m) + -a * (((m : ℝ) - ((p + r : ℕ) : ℝ)) / m) =
      -a * (((m : ℝ) - p) / m) := by
    rw [Nat.cast_add]
    ring
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div, ← Real.exp_add, he]

private lemma sum_shares (J : ℕ) (x : ℝ) :
    ∑ _j ∈ Finset.range (J+1), ENNReal.ofReal (x / ((J : ℝ) + 1)) =
      ENNReal.ofReal x := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), Nat.cast_add, Nat.cast_one,
    mul_div_cancel₀ _ (by positivity)]

/-- At each remaining slab p sum over the possible first levels j. The
factor paid by the first test accounts for exactly L·2^j slabs. Only the
events beginning at or beyond p + L·2^j need to be tested afterwards. -/
lemma allBad_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {B : Set ℤ} {s₀ ℓ : Time}
    {m J L : ℕ} {E : ℕ → ℕ → Set ClockField} {a : ℝ}
    (hc : MarkedClocks α P N M) (hL : 0 < L) (hJ : 2 ^ J ≤ m) (ha : 0 ≤ a)
    (hE : ∀ q < m, ∀ j ≤ J, IsLocal
      (strip B (blockEnd s₀ ℓ (q + L * 2^j)) (blockEnd s₀ ℓ q)) (E q j))
    (prob : ∀ q < m, ∀ j ≤ J, P {ω | fieldOf (N ω) (M ω) ∈ E q j} ≤
      ENNReal.ofReal (Real.exp (-a * (((L * 2^j : ℕ) : ℝ) / m)) / ((J : ℝ) + 1))) :
    P {ω | fieldOf (N ω) (M ω) ∈ allBad E m J 0} ≤ ENNReal.ofReal (Real.exp (-a)) := by
  let Q := fun p : ℕ => P {ω | fieldOf (N ω) (M ω) ∈ allBad E m J p}
  have last (p : ℕ) (hp : m ≤ p) :
      Q p ≤ ENNReal.ofReal (Real.exp (-a * (((m : ℝ) - p) / m))) := by
    refine le_trans prob_le_one ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply Real.one_le_exp_iff.mpr
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hp)) (Nat.cast_nonneg m))
  have bound (k : ℕ) : ∀ p : ℕ, m ≤ p + k →
      Q p ≤ ENNReal.ofReal (Real.exp (-a * (((m : ℝ) - p) / m))) := by
    induction k with
    | zero => exact fun p hp => last p hp
    | succ k ih =>
      intro p hp
      rcases le_or_gt m p with h | h
      · exact last p h
      refine (allBad_step hc hJ hE h).trans ?_
      refine le_trans ?_ (sum_shares J (Real.exp (-a * (((m : ℝ) - p) / m)))).le
      refine Finset.sum_le_sum fun j hj => ?_
      have hpos : 0 < L * 2^j := Nat.mul_pos hL (by positivity)
      have rem := ih (p + L * 2^j) (by omega)
      have now := prob p h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      exact (mul_le_mul' now rem).trans_eq (skip_product a m J p (L * 2^j))
  have hpos : 0 < m := lt_of_lt_of_le (by positivity) hJ
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have H := bound m 0 (by simp)
  rw [Nat.cast_zero,sub_zero,div_self hm,mul_one] at H
  exact H

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open Set

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical
open Cell (ClockField)

/-- The first entry combines all short tests. For each longer scale a
single test checks the entire list. An unused index gives the empty set. -/
def greedyEvent (E : ℕ → ℕ → Set ClockField) (m : ℕ) : ℕ → Set ClockField
  | 0 => allBad E m (Nat.log 2 m) 0
  | j+1 => if m < 2^j then ⋃ q : Fin m, E q.val j else ∅

def greedyRadius (m : ℕ) (ℓ : Time) : ℕ → ℝ
  | 0 => m * (ℓ : ℝ)
  | j+1 => (2 : ℝ)^j * ℓ

variable {m : ℕ} {ℓ : Time} {E : ℕ → ℕ → Set ClockField}

/-- The same q avoids every level, including arbitrarily large ones. -/
lemma greedy_good {x : ClockField} (hx : ∀ e, x ∉ greedyEvent E m e) :
    ∃ q < m, ∀ j, x ∉ E q j := by
  by_contra h
  apply hx 0
  change x ∈ allBad E m (Nat.log 2 m) 0
  intro q _ hqm
  by_contra hshort
  apply h
  refine ⟨q,hqm,fun j hj => ?_⟩
  rcases le_or_gt j (Nat.log 2 m) with hle | hgt
  · exact hshort ⟨j,hle,hj⟩
  · have hbig : m < 2^j := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) hgt)
    apply hx (j+1)
    rw [greedyEvent,ite_eq_left hbig]
    exact mem_iUnion.mpr ⟨⟨q,hqm⟩,hj⟩

lemma greedyRadius_lower (hm : 1 ≤ m) (hℓ : 1 ≤ (ℓ : ℝ)) (e : ℕ) :
    (ℓ : ℝ) ≤ greedyRadius m ℓ e ∧ (e : ℝ) ≤ greedyRadius m ℓ e := by
  cases e with
  | zero =>
    rw [greedyRadius,Nat.cast_zero]
    exact ⟨le_mul_of_one_le_left ℓ.2 (by exact_mod_cast hm),by positivity⟩
  | succ j =>
    rw [greedyRadius]
    have h : (j.succ : ℝ) ≤ (2 : ℝ)^j := by
      exact_mod_cast (show j.succ ≤ 2^j from Nat.lt_two_pow_self)
    exact ⟨le_mul_of_one_le_left ℓ.2 (one_le_pow₀ one_le_two),
      h.trans (le_mul_of_one_le_right (by positivity) hℓ)⟩

lemma greedy_count {K : ℝ} (hm : 1 ≤ m) (hℓ : 1 ≤ (ℓ : ℝ)) (hK : 1 ≤ K) (j : ℕ) :
    {e : ℕ | greedyRadius m ℓ e ≤ 2^j ∧ (2 : ℝ)^j ≤ 2 * greedyRadius m ℓ e}.encard ≤
      ((⌈K * (1 + (2 : ℝ)^j)^K⌉₊ : ℕ) : ℕ∞) := by
  have sub : {e : ℕ | greedyRadius m ℓ e ≤ 2^j ∧ (2 : ℝ)^j ≤ 2 * greedyRadius m ℓ e} ⊆
      (Finset.range (2^j + 1) : Set ℕ) := by
    rintro e ⟨he,-⟩
    have h : e ≤ 2^j := by exact_mod_cast ((greedyRadius_lower hm hℓ e).2.trans he)
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  refine (encard_le_encard sub).trans ?_
  rw [encard_coe_eq_coe_finsetCard,Finset.card_range]
  have hy : (1 : ℝ) ≤ 1 + 2^j := le_add_of_nonneg_right (by positivity)
  have hz : 1 + (2 : ℝ)^j ≤ (1 + (2 : ℝ)^j)^K := by
    simpa using Real.rpow_le_rpow_of_exponent_le hy hK
  have hnum : ((2^j + 1 : ℕ) : ℝ) ≤ K * (1 + (2 : ℝ)^j)^K := by
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,add_comm]
    exact hz.trans (le_mul_of_one_le_left (by positivity) hK)
  have h : 2^j + 1 ≤ ⌈K * (1 + (2 : ℝ)^j)^K⌉₊ := by
    exact_mod_cast hnum.trans (Nat.le_ceil _)
  exact_mod_cast h

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open Set

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical
open Cell (ClockField)
open Cell.BoxRedraw (strip)
open Cell.SpatialTest (IsLocal box isLocal_empty)
open BarTest (band)

variable {m L : ℕ} {h K : ℝ} {s₀ ℓ : Time} {i : ℤ} {E : ℕ → ℕ → Set ClockField}

/-- Give every short test the same spatial band before skipping slabs. -/
lemma greedy_small_local (hm : 1 ≤ m)
    (hE : ∀ q < m, ∀ j : ℕ, IsLocal
      (strip (band i ((L : ℝ) * max (h + m * (ℓ : ℝ)) ((2 : ℝ)^j * ℓ)))
        (blockEnd s₀ ℓ (q + L * 2^j)) (blockEnd s₀ ℓ q)) (E q j)) :
    ∀ q < m, ∀ j ≤ Nat.log 2 m, IsLocal
      (strip (band i ((L : ℝ) * max (h + m * (ℓ : ℝ)) (m * (ℓ : ℝ))))
        (blockEnd s₀ ℓ (q + L * 2^j)) (blockEnd s₀ ℓ q)) (E q j) := by
  intro q hq j hj
  have hpow : 2^j ≤ m := (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans
    (Nat.pow_log_le_self 2 (by omega))
  have hy : (2 : ℝ)^j * ℓ ≤ m * (ℓ : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hpow) ℓ.2
  refine (hE q hq j).mono fun z r hr => ⟨?_,hr.2⟩
  exact le_trans hr.1 (mul_le_mul_of_nonneg_left (max_le_max le_rfl hy) (Nat.cast_nonneg L))

/-- A strip starting at depth r ≤ (L+1)k and extending no later than s₀
fits one test of size kℓ, enlarged by the fixed factor K. -/
private lemma greedy_box {k r p : ℕ} {F : Set ClockField}
    (hm : 1 ≤ m) (hh : h ≤ (ℓ : ℝ)) (hK : 2 * ((L : ℝ)+1) ≤ K)
    (hk : m ≤ k) (hr : r ≤ (L+1)*k)
    (hf : IsLocal (strip (band i ((L : ℝ) * max (h + m * (ℓ : ℝ)) (k * (ℓ : ℝ))))
      (blockEnd s₀ ℓ r) (blockEnd s₀ ℓ p)) F) :
    IsLocal (box s₀ (K * (k * (ℓ : ℝ))).toNNReal i (K * (k * (ℓ : ℝ)))) F := by
  let Y := k * (ℓ : ℝ)
  have hY : 0 ≤ Y := by unfold Y; positivity
  have h₁ : h ≤ m * (ℓ : ℝ) := hh.trans (le_mul_of_one_le_left ℓ.2 (by exact_mod_cast hm))
  have h₂ : m * (ℓ : ℝ) ≤ Y :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) ℓ.2
  have hW : max (h + m * (ℓ : ℝ)) Y ≤ 2 * Y := max_le
    (by linarith only [h₁,h₂]) (by linarith only [hY])
  have hwidth : (L : ℝ) * max (h + m * (ℓ : ℝ)) Y ≤ K * Y := by
    calc
      _ ≤ (L : ℝ) * (2 * Y) := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg L)
      _ = (2 * (L : ℝ)) * Y := by ring
      _ ≤ K * Y := mul_le_mul_of_nonneg_right (by linarith only [hK]) hY
  have hdepth : (r : Time) * ℓ ≤ (K * Y).toNNReal := by
    have hK₀ : 0 ≤ K := by linarith [Nat.cast_nonneg (α := ℝ) L]
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ (mul_nonneg hK₀ hY),
      NNReal.coe_mul,NNReal.coe_natCast]
    have hr' : (r : ℝ) ≤ ((L : ℝ)+1) * k := by exact_mod_cast hr
    calc
      _ ≤ ((L : ℝ)+1) * k * ℓ := mul_le_mul_of_nonneg_right hr' ℓ.2
      _ = ((L : ℝ)+1) * Y := mul_assoc _ _ _
      _ ≤ K * Y := mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) L]) hY
  refine hf.mono fun z t ht => ?_
  exact ⟨le_trans ht.1 hwidth, (tsub_le_tsub_left hdepth s₀).trans_lt ht.2.1,
    ht.2.2.trans tsub_le_self⟩

lemma greedy_local (hm : 1 ≤ m) (hh : h ≤ (ℓ : ℝ)) (hK : 2 * ((L : ℝ)+1) ≤ K)
    (hE : ∀ q < m, ∀ j : ℕ, IsLocal
      (strip (band i ((L : ℝ) * max (h + m * (ℓ : ℝ)) ((2 : ℝ)^j * ℓ)))
        (blockEnd s₀ ℓ (q + L * 2^j)) (blockEnd s₀ ℓ q)) (E q j)) (e : ℕ) :
    IsLocal (box s₀ (K * greedyRadius m ℓ e).toNNReal i (K * greedyRadius m ℓ e))
      (greedyEvent E m e) := by
  cases e with
  | zero =>
    rw [greedyEvent,greedyRadius]
    exact greedy_box hm hh hK le_rfl le_rfl
      (allBad_local 0 (Nat.pow_log_le_self 2 (by omega)) (greedy_small_local hm hE))
  | succ j =>
    rw [greedyEvent,greedyRadius]
    split
    · next hbig =>
      refine IsLocal.iUnion fun q : Fin m => ?_
      have hr : q.val + L * 2^j ≤ (L+1) * 2^j := by
        rw [add_mul,one_mul,add_comm (L * 2^j)]
        exact Nat.add_le_add (q.isLt.le.trans hbig.le) le_rfl
      have hq := hE q.val q.isLt j
      have he : ((2^j : ℕ) : ℝ) = (2 : ℝ)^j := by norm_cast
      rw [← he] at hq ⊢
      exact greedy_box hm hh hK hbig.le hr hq
    · exact isLocal_empty _

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical
open Cell (ClockField Bits fieldOf)
open Cell.BoxRedraw (strip)
open Cell.SpatialTest (IsLocal box)
open Cell.Redraw (TestList failed)
open BarTest (band)

/-- Beyond the list scale pay for every possible slab, absorbing their
number with half the exponent. -/
private lemma greedy_cost {om : ℝ} (h1 : om < 1) (L : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ 2 * ((L : ℝ)+1) ≤ K ∧
      ∀ X Y : ℝ, 1 ≤ Y → X ≤ Y →
        X * Real.exp (-(Y^(1-om))) ≤ K * Real.exp (-(1/2 * Y^(1-om))) := by
  obtain ⟨D,hD,hpoly⟩ := Cell.Slab.poly_exp (K := 1) (d := 1/2) (β := 1-om)
    zero_le_one (by norm_num) (by linarith)
  let K := max D (2 * ((L : ℝ)+1))
  have hDK : D ≤ K := le_max_left _ _
  refine ⟨K,hD.trans hDK,le_max_right _ _,fun X Y hY hX => ?_⟩
  have hB := hpoly Y hY
  rw [Real.rpow_one] at hB
  have h : X ≤ D * Real.exp (1/2 * Y^(1-om)) :=
    (hX.trans (le_add_of_nonneg_left zero_le_one)).trans hB
  calc
    _ ≤ D * Real.exp (1/2 * Y^(1-om)) * Real.exp (-(Y^(1-om))) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = D * Real.exp (-(1/2 * Y^(1-om))) := by
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hDK (Real.exp_pos _).le

/-- The short scales share a single entry. The long scales are paid for
separately, so that the surviving slab works at every scale. -/
theorem greedy_list.{u} {L : ℕ} {om : ℝ}
    (hL : 1 ≤ L) (h0 : 0 < om) (h1 : om < 1) :
    ∃ K c : ℝ, 1 ≤ K ∧ 0 < c ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
        {m : ℕ} {h : ℝ} {s₀ s ℓ : Time} {i : ℤ} {E : ℕ → ℕ → Set ClockField},
      MarkedClocks α P N M → 1 ≤ m → 1 ≤ h → h ≤ (ℓ : ℝ) → s₀ ≤ s →
      (∀ q < m, ∀ j : ℕ, IsLocal
        (strip (band i ((L : ℝ) * max (h + m * (ℓ : ℝ)) ((2 : ℝ)^j * ℓ)))
          (blockEnd s₀ ℓ (q + L * 2^j)) (blockEnd s₀ ℓ q)) (E q j)) →
      (∀ q < m, ∀ j : ℕ, 2^j ≤ m →
        P {ω | fieldOf (N ω) (M ω) ∈ E q j} ≤ ENNReal.ofReal
          (Real.exp (-((m * (ℓ : ℝ))^(1-om)) * (((L * 2^j : ℕ) : ℝ) / m)) / ((m : ℝ)+1))) →
      (∀ q < m, ∀ j : ℕ, m ≤ 2^j →
        P {ω | fieldOf (N ω) (M ω) ∈ E q j} ≤
          ENNReal.ofReal (Real.exp (-(((2 : ℝ)^j * ℓ)^(1-om))))) →
      ∃ (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField),
        TestList P N M s i om 1 K c h lev u z (fun _ => univ) F ∧
        ∀ H, H ∉ failed s (fun _ => univ) F → ∃ q < m, ∀ j, H ∉ E q j := by
  obtain ⟨K,hK,hsize,cost⟩ := greedy_cost h1 L
  refine ⟨K+1,(1/2)/2,by linarith,by norm_num,?_⟩
  intro Ω _ P _ N M α m h s₀ s ℓ i E hc hm hh hℓ hs hE small large
  have hl : 1 ≤ (ℓ : ℝ) := hh.trans hℓ
  have hy (e : ℕ) : 1 ≤ greedyRadius m ℓ e := hl.trans (greedyRadius_lower hm hl e).1
  have hP (e : ℕ) : P {ω | fieldOf (N ω) (M ω) ∈ greedyEvent E m e} ≤
      ENNReal.ofReal (K * Real.exp (-(1/2 * (greedyRadius m ℓ e)^(1-om)))) := by
    have he := hy e
    cases e with
    | zero =>
      rw [greedyRadius] at he
      rw [greedyEvent,greedyRadius]
      have hJ : 2^(Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 (by omega)
      have ha : 0 ≤ (m * (ℓ : ℝ))^(1-om) := by positivity
      have c := cost 1 _ he he
      rw [one_mul] at c
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal c)
      refine allBad_prob hc hL hJ ha (greedy_small_local hm hE) ?_
      intro q hq j hj
      have hj' := (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans hJ
      refine (small q hq j hj').trans (ENNReal.ofReal_le_ofReal ?_)
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
        (add_le_add_left (Nat.cast_le.mpr (Nat.log_le_self 2 m)) _)
    | succ j =>
      rw [greedyRadius] at he
      rw [greedyEvent,greedyRadius]
      split
      · next hbig =>
        let U := fun q : Fin m => {ω | fieldOf (N ω) (M ω) ∈ E q.val j}
        have eu : {ω | fieldOf (N ω) (M ω) ∈ ⋃ q : Fin m, E q.val j} = ⋃ q, U q := by
          ext ω
          simp only [U,mem_ofPred_eq,mem_iUnion]
        have hmY : (m : ℝ) ≤ (2 : ℝ)^j * ℓ :=
          le_trans (by exact_mod_cast hbig.le : (m : ℝ) ≤ (2 : ℝ)^j)
            (le_mul_of_one_le_right (by positivity) hl)
        rw [eu]
        refine (measure_iUnion_fintype_le P U).trans ?_
        refine (Finset.sum_le_sum (fun (q : Fin m) _ => large q.val q.isLt j hbig.le)).trans ?_
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        exact ENNReal.ofReal_le_ofReal (cost _ _ he hmY)
      · simp
  obtain ⟨lev,u,z,F,hlist,pass⟩ := Cell.Slab.list_of_tests
    (c₀ := 1) (h := h) (μ := P) (N := N) (M := M) (s := s) (c := 1/2)
    h0 h1 hK (by norm_num) i (greedyRadius m ℓ) (fun _ => s₀) (fun _ => i) (greedyEvent E m)
    hy (fun e => by rw [one_mul]; exact hℓ.trans (greedyRadius_lower hm hl e).1)
    (fun _ => hs) (greedy_local hm hℓ hsize hE) hP (greedy_count hm hl hK)
  exact ⟨lev,u,z,F,hlist,fun H hH => greedy_good (pass H hH)⟩

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
