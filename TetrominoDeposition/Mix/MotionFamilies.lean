/-
Le Chen. The tests of motion as families. A test of radius at least h^E
pays for itself. For the smaller ones and for the extra test G, slabs further apart than h^E
are independent, and one of them passes. Book, Chapter 19, L:mix-a19, "Lists" and "Finding the
slab and paying for the tests", with single slabs in place of lists.
-/
module

public import TetrominoDeposition.Mix.MotionTests

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Graphical (Time good)
open Ages (Diagram)
open Cell (ClockField clocksOf)
open Cell.SpatialTest Cell.BoxRedraw Cell.Competition

universe v

variable {γ : ℝ} {P : ℕ} {B A a om D C c V : ℝ} {E : ℕ}

/-- A union over the proofs of a proposition. -/
lemma local_if {A : Cell.Tag → Set Time} {q : Prop} {G : q → Set ClockField}
    (h : ∀ hq, IsLocal A (G hq)) : IsLocal A (⋃ hq, G hq) := by
  by_cases hq : q
  · simpa [hq] using h hq
  · simpa [hq] using isLocal_empty A

/-- A choice of the tests of motion for every case. -/
def Chosen (om D C c V : ℝ)
    (T : (Z : SlabCase.{v} γ P B A a) → Time → Time → ℤ → ℕ → Set ClockField) : Prop :=
  ∀ (Z : SlabCase.{v} γ P B A a) (t s : Time) (y : ℤ), 1 ≤ (s:ℝ) → s ≤ t →
    MotionSets Z.X D om C c V Z.δ t s y (T Z t s y)

variable {T : (Z : SlabCase.{v} γ P B A a) → Time → Time → ℤ → ℕ → Set ClockField}

namespace SlabCase

variable (Z : SlabCase.{v} γ P B A a)

lemma place_high (hγ : γ ≤ 1) :
    ((Finset.range Z.N ×ˢ Z.pieces ×ˢ Z.offs).card : ℝ) ≤ 10^45 * Z.h ^ (4 * (P+2)) := by
  rw [Finset.card_product, Finset.card_product, Finset.card_range]
  push_cast
  have hh := Z.h_pos
  have g1 : Z.h ^ P ≤ Z.h ^ (P+2) := pow_le_pow_right₀ Z.one (by omega)
  have g2 := Z.N_high
  calc (Z.N:ℝ) * (Z.pieces.card * Z.offs.card) ≤
        (2 * Z.h ^ (P+2)) * ((10^28 * Z.h ^ (2 * (P+2))) * (10^14 * Z.h ^ (P+2))) :=
        mul_le_mul (by linarith) (mul_le_mul (Z.pieces_high hγ) (Z.offs_high hγ) (Nat.cast_nonneg _)
          (by positivity)) (by positivity) (by positivity)
    _ = 2 * 10^42 * Z.h ^ (4 * (P+2)) := by
        rw [show 4 * (P+2) = (P+2) + 2 * (P+2) + (P+2) by ring, pow_add, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end SlabCase

/-- **The tests of large radius.** -/
theorem paid_high (hT : Chosen om D C c V T) (hγ : γ ≤ 1) (h0 : 0 < om) (h1 : om < 1)
    (hD : 0 < D) (hC : 0 < C) (hc : 0 < c) (hV : 1 ≤ V) (hE1 : 1 ≤ E)
    (hE : γ * D ≤ E * (om/2)) :
    Paid.{v} (γ := γ) (P := P) (B := B) (A := A) (a := a) om fun Z k ω =>
      ∀ i < Z.N, ∀ p ∈ Z.pieces, Z.Piece i p → ∀ y : ℤ, |(y:ℝ) - k| ≤ Z.Λ → ∀ e : ℕ,
        Z.h ^ E ≤ 2 ^ e * Z.pieceLen p →
          clocksOf Z.X.N Z.X.B ω ∉ T Z (Z.pieceTop i p) (Z.pieceLen p) y e := by
  classical
  have hκ : 0 < ((10:ℝ)^12) ^ (-D) := by positivity
  refine paid_of (ρ := 1) (K := max C (10^45)) (c₀ := c * ((10:ℝ)^12) ^ (-D) / V / 2) (H := 1)
    (n := 4 * (P+2)) one_pos (by positivity) (by positivity) le_rfl fun Z _ => ?_
  let J : Finset (ℕ × (ℕ × ℕ) × ℤ) :=
    {j ∈ Finset.range Z.N ×ˢ Z.pieces ×ˢ Z.offs | Z.Piece j.1 j.2.1}
  have hh := Z.h_pos
  have hJ {j : ℕ × (ℕ × ℕ) × ℤ} (hj : j ∈ J) :
      Z.h ≤ Z.pieceLen j.2.1 ∧ Z.pieceLen j.2.1 ≤ Z.pieceTop j.1 j.2.1 ∧
        Z.pieceTop j.1 j.2.1 ≤ Z.r := by
    obtain ⟨hj,hp⟩ := Finset.mem_filter.1 hj
    obtain ⟨a1,a2,a3,-⟩ := SlabCase.piece_facts j.1
      (Finset.mem_range.1 (Finset.mem_product.1 hj).1) _ hp
    exact ⟨a1,a2,a3.trans (tsub_le_self.trans Z.r₀_le)⟩
  have ex : ∀ j : ℕ × (ℕ × ℕ) × ℤ, ∃ e₀ : ℕ, j ∈ J →
      Z.h ^ E ≤ 2 ^ e₀ * Z.pieceLen j.2.1 ∧ ∀ e, Z.h ^ E ≤ 2 ^ e * Z.pieceLen j.2.1 → e₀ ≤ e := by
    intro j
    by_cases hj : j ∈ J
    · have : ∃ e : ℕ, Z.h ^ E ≤ 2 ^ e * (Z.pieceLen j.2.1 : ℝ) := by
        obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (Z.h ^ E) (one_lt_two (α := ℝ))
        exact ⟨e,he.le.trans (le_mul_of_one_le_right (by positivity) (Z.one.trans (hJ hj).1))⟩
      exact ⟨Nat.find this,fun _ => ⟨Nat.find_spec this,fun e he => Nat.find_min' this he⟩⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose e₀ he₀ using ex
  have scale (e : ℕ) (j : ℕ × (ℕ × ℕ) × ℤ) :
      2 ^ e * (V * (2 ^ e₀ j * (Z.pieceLen j.2.1 : ℝ))) =
        V * (2 ^ (e₀ j + e) * Z.pieceLen j.2.1) := by rw [pow_add]; ring
  have motion {j : ℕ × (ℕ × ℕ) × ℤ} (hj : j ∈ J) (i : ℤ) := hT Z (Z.pieceTop j.1 j.2.1)
    (Z.pieceLen j.2.1) i (Z.one.trans (hJ hj).1) (hJ hj).2.1
  refine tests_of_mesh (D := fun j => V * (2 ^ e₀ j * (Z.pieceLen j.2.1 : ℝ)))
    (v := fun j => Z.r - Z.pieceTop j.1 j.2.1) (x := fun j => j.2.2)
    (T := fun e j i => T Z (Z.pieceTop j.1 j.2.1) (Z.pieceLen j.2.1) i (e₀ j + e))
    Z.one one_pos (by positivity) (by positivity) h0 h1 J ?_ ?_ ?_ ?_ ?_
  · refine (show (J.card : ℝ) ≤ _ from by exact_mod_cast Finset.card_filter_le _ _).trans
      ((Z.place_high hγ).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · intro j hj
    have g1 : Z.h ≤ Z.h ^ E := le_self_pow₀ Z.one (by omega)
    have g2 := (he₀ j hj).1
    have g3 : 2 ^ e₀ j * (Z.pieceLen j.2.1 : ℝ) ≤ V * (2 ^ e₀ j * Z.pieceLen j.2.1) :=
      le_mul_of_one_le_left (by positivity) hV
    exact ⟨by linarith [Z.one],by linarith,tsub_le_self⟩
  · intro e j hj i
    have g := (motion hj i).loc (e₀ j + e)
    rw [back_age (hJ hj).2.2, scale]
    exact g
  · intro e j hj i
    have g2 : Z.h ^ E ≤ 2 ^ (e₀ j + e) * (Z.pieceLen j.2.1 : ℝ) := by
      refine (he₀ j hj).1.trans (mul_le_mul_of_nonneg_right ?_ NNReal.zero_le_coe)
      exact pow_le_pow_right₀ one_le_two (by omega)
    have pays := high_pays Z.one hD Z.gain h0 hE g2
    refine ((motion hj i).chance (e₀ j + e)).trans (mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity))
    rw [scale, neg_le_neg_iff]
    generalize 2 ^ (e₀ j + e) * (Z.pieceLen j.2.1 : ℝ) = R at *
    have hR : 0 ≤ R := le_trans (by positivity) g2
    have k1 : (V * R) ^ (1 - om) ≤ V * R ^ (1 - om) := by
      rw [Real.mul_rpow (by linarith) hR]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le hV (by linarith)).trans_eq (Real.rpow_one V)
    calc c * ((10:ℝ)^12) ^ (-D) / V * (V * R) ^ (1 - om) ≤
          c * ((10:ℝ)^12) ^ (-D) / V * (V * R ^ (1 - om)) :=
          mul_le_mul_of_nonneg_left k1 (by positivity)
      _ = c * (((10:ℝ)^12) ^ (-D) * R ^ (1 - om)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left pays hc.le
  · refine ae_of_all _ fun ω k hk i hi p hp hpi y hy e he => ?_
    have hj : (i,p,y-k) ∈ J := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hi,
      Finset.mem_product.2 ⟨hp,Z.mem_offs hy⟩⟩,hpi⟩
    have g := hk (e - e₀ (i,p,y-k)) (i,p,y-k) hj
    have o := (he₀ _ hj).2 e he
    rw [Nat.add_sub_cancel' o] at g
    simpa using g

namespace SlabCase

variable (Z : SlabCase.{v} γ P B A a)

/-- The distance of the independent slabs. -/
def gap (V : ℝ) (E : ℕ) : ℕ := ⌈V * Z.h ^ E⌉₊ + 1

/-- The tests of one slab: the extra test near the site k, and the tests of motion of radius below
h^E. -/
def block (T : (Z : SlabCase.{v} γ P B A a) → Time → Time → ℤ → ℕ → Set ClockField) (E : ℕ) (k : ℤ)
    (i : ℕ) : Set ClockField :=
  (⋃ x ∈ Z.offs, boxTest Z.X (closeSites (k + x) (B * Z.l)) (slabTop Z.r₀ Z.l (i+1))
    (slabTop Z.r₀ Z.l i) (Z.G i (k + x))) ∪
  ⋃ p ∈ Z.pieces, ⋃ (_ : Z.Piece i p), ⋃ x ∈ Z.offs, ⋃ e : ℕ,
    ⋃ (_ : 2 ^ e * (Z.pieceLen p : ℝ) < Z.h ^ E),
      T Z (Z.pieceTop i p) (Z.pieceLen p) (k + x) e

/-- The radius of the whole region. -/
def far (V : ℝ) (E : ℕ) : ℝ := Z.Λ + V * Z.h ^ E + B * Z.l

/-- The tests of one slab read the sites of the region, and the ages down to the next slab in
use. -/
lemma block_local (hT : Chosen om D C c V T) (hB : 0 ≤ B) (hV : 1 ≤ V) (k : ℤ) {j : ℕ}
    (hi : Z.gap V E * j < Z.N) :
    IsLocal (strip (closeSites k (Z.far V E)) (Z.X.physical (slabTop Z.r₀ Z.l (Z.gap V E * (j+1))))
      (Z.X.physical (slabTop Z.r₀ Z.l (Z.gap V E * j)))) (Z.block T E k (Z.gap V E * j)) := by
  have hh := Z.h_pos
  have hVE : 0 ≤ V * Z.h ^ E := by positivity
  have hBl : 0 ≤ B * (Z.l:ℝ) := by positivity
  have near {x z : ℤ} {R : ℝ} (hx : x ∈ Z.offs) (hz : |(z:ℝ) - (k + x : ℤ)| ≤ R) :
      |(z:ℝ) - k| ≤ Z.Λ + R := by
    have h1 := mem_sitesIn.1 hx
    have h2 := abs_sub_le (z:ℝ) (k + x : ℤ) k
    push_cast at h1 h2 hz
    rw [add_sub_cancel_left] at h2
    rw [sub_zero] at h1
    linarith
  refine IsLocal.union (.iUnion fun x => local_if fun hx => ?_) (.iUnion fun p => local_if fun _ =>
    local_if fun hp => .iUnion fun x => local_if fun hx =>
    IsLocal.iUnion (ι := ℕ) fun e => local_if fun he => ?_)
  · refine (boxTest_local Z.X (Z.meas _ _)).mono (strip_grow Z.X (fun z hz => ?_) ?_ le_rfl)
    · refine le_trans (near hx hz) ?_
      unfold far; linarith
    · refine tsub_le_tsub_left (mul_le_mul' ?_ le_rfl) _
      have : 1 ≤ Z.gap V E := Nat.le_add_left 1 _
      exact_mod_cast (show Z.gap V E * j + 1 ≤ Z.gap V E * (j+1) by rw [mul_add]; omega)
  · obtain ⟨a1,a2,a3,a4⟩ := SlabCase.piece_facts (Z := Z) _ hi p hp
    have rad : V * (2 ^ e * (Z.pieceLen p : ℝ)) ≤ V * Z.h ^ E :=
      mul_le_mul_of_nonneg_left he.le (by linarith)
    refine ((hT Z _ _ _ (Z.one.trans a1) a2).loc e).mono (strip_grow Z.X (fun z hz => ?_) ?_ a3)
    · refine le_trans (near hx hz) ?_
      unfold far; linarith
    · refine le_trans ?_ (tsub_le_tsub_right (a4.trans tsub_le_self) _)
      rw [slabTop, slabTop, tsub_tsub]
      refine tsub_le_tsub_left ?_ _
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [Real.coe_toNNReal _ (by positivity)]
      have g1 : V * Z.h ^ E + 1 ≤ Z.gap V E := by
        unfold gap; push_cast; linarith [Nat.le_ceil (V * Z.h ^ E)]
      have g2 : (1:ℝ) ≤ Z.l := by linarith [Z.l_low, Z.one]
      have g3 := mul_le_mul_of_nonneg_right g1 Z.l.coe_nonneg
      have g4 := mul_le_mul_of_nonneg_left g2 hVE
      linarith

end SlabCase

/-- The tests of one slab fail rarely. -/
lemma block_rare (hT : Chosen om D C c V T) (hγ : γ ≤ 1) (h1 : om < 1) (hD : 0 < D) (hC : 0 < C)
    (hc : 0 < c) (hγD : γ * D ≤ 1/4) (hA : 0 ≤ A) (ha : 0 < a) (E : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ Z : SlabCase.{v} γ P B A a, H ≤ Z.h → ∀ (k : ℤ), ∀ i < Z.N,
      Z.X.law {ω | clocksOf Z.X.N Z.X.B ω ∈ Z.block T E k i} ≤ ENNReal.ofReal (Real.exp (-1)) := by
  classical
  have hκ : 0 < c * ((10:ℝ)^12) ^ (-D) := by positivity
  obtain ⟨H,hH,small⟩ := power_small (10^14 * A) (P+2) (s := 1/2) (ε := Real.exp (-1) / 2) ha
    (by norm_num) (by positivity)
  obtain ⟨H',-,small'⟩ := power_small (10^28 * (10^14 * (2 * C))) (2*(P+2) + (P+2) + E)
    (s := 1/4) (ε := Real.exp (-1) / 2) hκ (by norm_num) (by positivity)
  refine ⟨max H H',hH.trans (le_max_left _ _),fun Z hZ k i hi => ?_⟩
  have hh := Z.h_pos
  -- a finite union of sets with a common bound
  have fin {ι : Type} (s : Finset ι) (F : ι → Set Z.S) (p M : ℝ) (hp : 0 ≤ p)
      (hs : (s.card : ℝ) ≤ M) (h : ∀ x ∈ s, Z.X.law (F x) ≤ ENNReal.ofReal p) :
      Z.X.law (⋃ x ∈ s, F x) ≤ ENNReal.ofReal (M * p) := by
    refine (measure_biUnion_finset_le s F).trans ((Finset.sum_le_sum h).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul ((Nat.cast_nonneg _).trans hs)]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hs
  have first : Z.X.law (⋃ x ∈ Z.offs, slabFails Z.X Z.r₀ Z.l B Z.G i (k + x)) ≤
      ENNReal.ofReal (10^14 * Z.h ^ (P+2) * (A * Real.exp (-a * √Z.h))) :=
    fin _ _ _ _ (by positivity) (Z.offs_high hγ) fun x _ =>
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (Z.rare i hi _)
  let q : ℝ := C * Real.exp (-(c * ((10:ℝ)^12) ^ (-D) * Z.h ^ (1/4 : ℝ)))
  have one (p : ℕ × ℕ) (hp : Z.Piece i p) (y : ℤ) (e : ℕ) :
      Z.X.law {ω | clocksOf Z.X.N Z.X.B ω ∈ T Z (Z.pieceTop i p) (Z.pieceLen p) y e} ≤
        ENNReal.ofReal q := by
    obtain ⟨a1,a2,-⟩ := SlabCase.piece_facts (Z := Z) i hi p hp
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2
      (((hT Z _ _ y (Z.one.trans a1) a2).chance e).trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hC.le
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (low_rare Z.one hD Z.gain h1.le hγD ?_) hc.le
    exact a1.trans (le_mul_of_one_le_left (Z.pieceLen p).coe_nonneg (one_le_pow₀ one_le_two))
  have second : Z.X.law (⋃ p ∈ Z.pieces, ⋃ x ∈ Z.offs, ⋃ e ∈ Finset.range ⌈Z.h ^ E⌉₊,
      {ω | Z.Piece i p ∧ clocksOf Z.X.N Z.X.B ω ∈ T Z (Z.pieceTop i p) (Z.pieceLen p) (k + x) e}) ≤
      ENNReal.ofReal (10^28 * Z.h ^ (2*(P+2)) * (10^14 * Z.h ^ (P+2) * (2 * Z.h ^ E * q))) := by
    refine fin _ _ _ _ (by positivity) (Z.pieces_high hγ) fun p _ =>
      fin _ _ _ _ (by positivity) (Z.offs_high hγ) fun x _ =>
      fin _ _ _ _ (by positivity) ?_ fun e _ => ?_
    · rw [Finset.card_range]
      have k1 : 1 ≤ Z.h ^ E := one_le_pow₀ Z.one
      linarith [(Nat.ceil_lt_add_one (show 0 ≤ Z.h ^ E by positivity)).le]
    · by_cases hp : Z.Piece i p
      · simpa only [hp, true_and] using one p hp (k + x) e
      · simp [hp]
  have loc := ae_all_iff.2 fun y : ℤ => box_local Z.X (closeSites y (B * Z.l))
    (show slabTop Z.r₀ Z.l (i+1) ≤ slabTop Z.r₀ Z.l i from
      tsub_le_tsub_left (mul_le_mul' (by exact_mod_cast Nat.le_succ i) le_rfl) _)
  have cover : {ω | clocksOf Z.X.N Z.X.B ω ∈ Z.block T E k i} ≤ᵐ[Z.X.law]
      ((⋃ x ∈ Z.offs, slabFails Z.X Z.r₀ Z.l B Z.G i (k + x)) ∪
        ⋃ p ∈ Z.pieces, ⋃ x ∈ Z.offs, ⋃ e ∈ Finset.range ⌈Z.h ^ E⌉₊,
          {ω | Z.Piece i p ∧
            clocksOf Z.X.N Z.X.B ω ∈ T Z (Z.pieceTop i p) (Z.pieceLen p) (k + x) e} : Set Z.S) := by
    filter_upwards [loc] with ω hω hm
    rcases hm with hm | hm
    · obtain ⟨x,hx,hm⟩ := mem_iUnion₂.1 hm
      exact Or.inl (mem_iUnion₂.2 ⟨x,hx,(hω _ _).1 hm⟩)
    · obtain ⟨p,hp,hm⟩ := mem_iUnion₂.1 hm
      obtain ⟨hpi,hm⟩ := mem_iUnion.1 hm
      obtain ⟨x,hx,hm⟩ := mem_iUnion₂.1 hm
      obtain ⟨e,hm⟩ := mem_iUnion.1 hm
      obtain ⟨he,hm⟩ := mem_iUnion.1 hm
      obtain ⟨a1,-⟩ := SlabCase.piece_facts (Z := Z) i hi p hpi
      refine Or.inr (mem_iUnion₂.2 ⟨p,hp,mem_iUnion₂.2 ⟨x,hx,mem_iUnion₂.2 ⟨e,?_,hpi,hm⟩⟩⟩)
      rw [Finset.mem_range, Nat.lt_ceil]
      have k1 : (e:ℝ) < 2 ^ e := by exact_mod_cast Nat.lt_two_pow_self
      have k2 : (2:ℝ) ^ e ≤ 2 ^ e * Z.pieceLen p :=
        le_mul_of_one_le_right (by positivity) (Z.one.trans a1)
      linarith
  refine (measure_mono_ae cover).trans ((measure_union_le _ _).trans
    ((add_le_add first second).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have s1 := small Z.h ((le_max_left _ _).trans hZ)
  have s2 := small' Z.h ((le_max_right _ _).trans hZ)
  rw [← Real.sqrt_eq_rpow, ← neg_mul] at s1
  have e1 : 10^14 * Z.h ^ (P+2) * (A * Real.exp (-a * √Z.h)) =
      10^14 * A * Z.h ^ (P+2) * Real.exp (-a * √Z.h) := by ring
  have e2 : 10^28 * Z.h ^ (2*(P+2)) * (10^14 * Z.h ^ (P+2) * (2 * Z.h ^ E * q)) =
      10^28 * (10^14 * (2 * C)) * Z.h ^ (2*(P+2) + (P+2) + E) *
        Real.exp (-(c * ((10:ℝ)^12) ^ (-D) * Z.h ^ (1/4 : ℝ))) := by
    simp only [q]
    rw [pow_add, pow_add]; ring
  rw [e1, e2]
  linarith

/-- **One slab passes.** -/
theorem paid_block (hBl : BlockTests.{v}) (hT : Chosen om D C c V T) (hγ : γ ≤ 1) (h0 : 0 < om)
    (h1 : om < 1) (hD : 0 < D) (hC : 0 < C) (hc : 0 < c) (hV : 1 ≤ V) (hγD : γ * D ≤ 1/4)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (ha : 0 < a) (hEP : E ≤ P) (hP : (E:ℝ) + 2 ≤ P * om) :
    Paid.{v} (γ := γ) (P := P) (B := B) (A := A) (a := a) om fun Z k ω =>
      ∃ i < Z.N, clocksOf Z.X.N Z.X.B ω ∉ Z.block T E k i := by
  obtain ⟨H,hH,rare⟩ := block_rare (B := B) (P := P) hT hγ h1 hD hC hc hγD hA ha E
  let Cd : ℝ := 10^13 + V + 2 * 10^10 * B
  have hCd : 1 ≤ Cd := by simp only [Cd]; linarith
  refine paid_of (ρ := 1) (K := Real.exp 1) (c₀ := 1 / ((V+2) * Cd) / 2) (H := H)
    (n := 0) one_pos (by positivity) (by positivity) hH fun Z hZ => ?_
  have hh := Z.h_pos
  have hq : 0 < Z.gap V E := Nat.succ_pos _
  have hq' : (Z.gap V E : ℝ) ≤ V * Z.h ^ E + 2 := by
    unfold SlabCase.gap
    push_cast
    linarith [(Nat.ceil_lt_add_one (show 0 ≤ V * Z.h ^ E by positivity)).le]
  have g0 : 0 ≤ V * Z.h ^ E := by positivity
  have gB : 0 ≤ B * (Z.l:ℝ) := by positivity
  have hΛ : Z.len ≤ Z.Λ ∧ Z.h ≤ Z.Λ := by
    rw [SlabCase.Λ, SlabCase.reach_eq]
    constructor <;> linarith [Z.len_low, Z.one]
  have far1 : Z.Λ ≤ Z.far V E := by unfold SlabCase.far; linarith
  have far2 : Z.far V E ≤ Cd * Z.h ^ (P+2) := by
    have k1 : V * Z.h ^ E ≤ V * Z.h ^ (P+2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Z.one (by omega)) (by linarith)
    have k2 : B * Z.l ≤ B * (2 * 10^10 * Z.h ^ (P+2)) := by
      refine mul_le_mul_of_nonneg_left ((Z.l_high hγ).trans ?_) hB
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Z.one (by omega)) (by norm_num)
    simp only [Cd]
    unfold SlabCase.far
    linarith [Z.Λ_high hγ]
  let M := Z.N / Z.gap V E
  have small {j : ℕ} (hj : j < M) : Z.gap V E * j < Z.N :=
    (Nat.mul_lt_mul_of_pos_left hj hq).trans_le (Nat.mul_div_le _ _)
  have ant : Antitone fun j => slabTop Z.r₀ Z.l (Z.gap V E * j) := fun i j hij =>
    tsub_le_tsub_left (mul_le_mul' (by exact_mod_cast Nat.mul_le_mul_left _ hij) le_rfl) _
  have key (k : ℤ) := hBl Z.S Z.X (closeSites k (Z.far V E))
    (fun j => slabTop Z.r₀ Z.l (Z.gap V E * j)) ant (fun j => Z.block T E k (Z.gap V E * j))
    (ENNReal.ofReal (Real.exp (-1))) M
    (fun j hj => Z.block_local hT hB hV k (small hj)) fun j hj => rare Z hZ k _ (small hj)
  have card : ((({()} : Finset Unit).card : ℕ) : ℝ) ≤ Real.exp 1 * Z.h ^ 0 := by
    simp only [Finset.card_singleton, Nat.cast_one, pow_zero, mul_one]
    exact Real.one_le_exp zero_le_one
  refine tests_of_one (D := fun _ => Z.far V E) (v := fun _ => Z.r - Z.r₀) (x := fun _ => 0)
    (T := fun _ i => {x | ∀ j < M, x ∈ Z.block T E i (Z.gap V E * j)})
    Z.one one_pos (by positivity) (by positivity) h0 h1 {()} card ?_ ?_ ?_ ?_
  · exact fun _ _ => ⟨by linarith [Z.one],by linarith,tsub_le_self⟩
  · intro _ _ i
    have top0 : slabTop Z.r₀ Z.l (Z.gap V E * 0) = Z.r₀ := by simp [slabTop]
    refine (key i).1.mono (strip_grow Z.X le_rfl ?_ ?_)
    · rw [back_age Z.r₀_le]
      refine tsub_le_tsub_left ?_ _
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      push_cast
      have : (Z.gap V E:ℝ) * M ≤ Z.N := by exact_mod_cast Nat.mul_div_le _ _
      exact (mul_le_mul_of_nonneg_right this Z.l.coe_nonneg).trans (hΛ.1.trans far1)
    · rw [back_age Z.r₀_le]
      exact top0.le
  · intro _ _ i
    refine le_trans ?_ (blocks_pay Z.one h0 h1 hV hCd hEP hP (by linarith) far2 Z.N_low hq hq')
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((key i).2.trans_eq ?_)
    rw [ENNReal.ofReal_pow (Real.exp_pos _).le]
  · refine ae_of_all _ fun ω k hk => ?_
    have g := hk () (Finset.mem_singleton_self _)
    rw [add_zero, mem_ofPred_eq] at g
    push Not at g
    obtain ⟨j,hj,g⟩ := g
    exact ⟨_,small hj,g⟩

end TetrominoDeposition.Mix
