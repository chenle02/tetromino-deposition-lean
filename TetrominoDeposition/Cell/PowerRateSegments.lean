/-
Le Chen. Time segments of length k. The letters of a field with the index of their segment are
a measurable function of the field; the sites of the path in each segment are read from them.
A tube: for each segment the sites within w of a given site, both colours, over the segment. A
tube that holds the path in each segment covers the region of the path. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerRateGain

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Extra

open Graphical Competition

/-- The index j of the segment (j k, (j+1) k] that holds the time v. -/
def seg (k : ℕ) (v : Time) : ℕ := ⌈(v : ℝ) / k⌉₊ - 1

lemma seg_mono (k : ℕ) : Monotone (seg k) := fun _ _ hab =>
  Nat.sub_le_sub_right (Nat.ceil_mono (div_le_div_of_nonneg_right (by exact_mod_cast hab)
    (Nat.cast_nonneg k))) 1

lemma seg_meas (k : ℕ) : Measurable (seg k) :=
  (Measurable.of_discrete (f := fun c : ℕ => c - 1)).comp
    (Nat.measurable_ceil.comp (measurable_coe_nnreal_real.div_const _))

lemma seg_spec {k : ℕ} (hk : 0 < k) {v : Time} (hv : 0 < v) :
    ((seg k v * k : ℕ) : ℝ) < v ∧ (v : ℝ) ≤ ((seg k v + 1) * k : ℕ) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have pos : 0 < ⌈(v : ℝ) / k⌉₊ := Nat.ceil_pos.mpr (div_pos hvr hkr)
  have e : seg k v + 1 = ⌈(v : ℝ) / k⌉₊ := by unfold seg; omega
  have up : (v : ℝ) / k ≤ ⌈(v : ℝ) / k⌉₊ := Nat.le_ceil _
  have lo : ((seg k v : ℕ) : ℝ) < (v : ℝ) / k := Nat.lt_ceil.mp (by omega)
  constructor
  · push_cast
    exact (lt_div_iff₀ hkr).mp lo
  · rw [e]
    push_cast
    exact (div_le_iff₀ hkr).mp up

variable (d : ℤ) (L : ℕ)

/-- The letters of the box with the index of their segment, latest first. -/
def wordSeg (T : Time) (k : ℕ) (x : ClockField) : List (Letter × ℕ) :=
  (keysTimed d L x T).map fun q => (q.1, seg k q.2)

lemma wordSeg_fst (T : Time) (k : ℕ) (x : ClockField) :
    (wordSeg d L T k x).map Prod.fst = wordAt d L T x := by
  simp only [wordSeg, wordAt, List.map_map]
  rfl

lemma wordSeg_meas (T : Time) (k : ℕ) : @Measurable _ _ _ ⊤ (wordSeg d L T k) := by
  intro s _
  rw [← Set.biUnion_preimage_singleton]
  refine MeasurableSet.biUnion s.to_countable fun l _ => ?_
  have key : ∀ x, wordSeg d L T k x = (keysOf d L x T).map fun z =>
      (((z.1, bitsOf x T z), seg k (keyStamp x T z)) : Letter × ℕ) := by
    intro x
    simp only [wordSeg, keysTimed, List.map_map]
    rfl
  have e : wordSeg d L T k ⁻¹' {l} = ⋃ K : List Key, ({x | keysOf d L x T = K} ∩
      {x | K.map (fun z => (((z.1, bitsOf x T z), seg k (keyStamp x T z)) : Letter × ℕ)) = l}) := by
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, key, Set.mem_iUnion]
    constructor
    · intro hx
      exact ⟨keysOf d L x T, rfl, hx⟩
    · rintro ⟨K, hK, hl⟩
      rw [show keysOf d L x T = K from hK]
      exact hl
  rw [e]
  refine MeasurableSet.iUnion fun K => (keysOf_set d L T K).inter (map_set _ (fun z v => ?_) K l)
  have m : Measurable fun x : ClockField =>
      (((z.1, bitsOf x T z), seg k (keyStamp x T z)) : Letter × ℕ) :=
    (measurable_const.prodMk (bitsOf_meas T z)).prodMk ((seg_meas k).comp (keyStamp_meas T z))
  exact m (measurableSet_singleton v)

/-- The pairs (site, segment) of the path of a word with segment indices, into
y, from the segment J down. -/
def segSites : List (Letter × ℕ) → Profile ℝ → ℤ → ℕ → List (ℤ × ℕ)
  | [], _, y, J => (List.range (J + 1)).map fun j => (y, j)
  | zj :: W, h, y, J =>
      (((List.range (J + 1)).filter fun j => decide (zj.2 ≤ j)).map fun j => (y, j)) ++
        segSites W h (pathBelow zj.1 ((W.map Prod.fst).foldr readRow h) y) zj.2

/-- A time of a box of the region of the path is at a site of the path in its
segment. -/
lemma tube_segs (k : ℕ) (Q : List (Letter × Time)) (h : Profile ℝ) (y : ℤ) (u₀ : Time) :
    ∀ o ∈ tubeL Q h y u₀, ∀ u : Time, o.2.1 < u → u ≤ o.2.2 →
      (o.1.1, seg k u) ∈ segSites (Q.map fun q => (q.1, seg k q.2)) h y (seg k u₀) := by
  induction Q generalizing y u₀ with
  | nil =>
    intro o ho u _ h2
    simp only [tubeL, cols, List.mem_cons, List.not_mem_nil, or_false] at ho
    simp only [List.map_nil, segSites, List.mem_map, List.mem_range]
    rcases ho with rfl | rfl <;> exact ⟨seg k u, Nat.lt_succ_of_le (seg_mono k h2), rfl⟩
  | cons q Q ih =>
    intro o ho u h1 h2
    have e : (Q.map fun q : Letter × Time => (q.1, seg k q.2)).map Prod.fst = Q.map Prod.fst := by
      rw [List.map_map]
      rfl
    simp only [tubeL, List.mem_append] at ho
    simp only [List.map_cons, segSites, List.mem_append, e]
    rcases ho with ho | ho
    · left
      simp only [cols, List.mem_cons, List.not_mem_nil, or_false] at ho
      simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      rcases ho with rfl | rfl <;>
        exact ⟨seg k u, ⟨Nat.lt_succ_of_le (seg_mono k h2), seg_mono k h1.le⟩, rfl⟩
    · right
      exact ih _ q.2 o ho u h1 h2

/-! ### Tubes -/

open scoped Classical in
/-- For each of the m segments of length k: the sites within w of s j, both
colours, over the segment. -/
def tubeOf (k m w : ℕ) (s : ℕ → ℤ) : Finset Observation :=
  (Finset.range m).biUnion fun j =>
    ((Finset.Icc (s j - w) (s j + w)) ×ˢ (Finset.univ : Finset Bool)).image
      fun p => (p, ((j * k : ℕ) : Time), (((j + 1) * k : ℕ) : Time))

lemma mem_tubeOf {k m w : ℕ} {s : ℕ → ℤ} {o : Observation} :
    o ∈ tubeOf k m w s ↔ ∃ j < m, o.1.1 ∈ Finset.Icc (s j - w) (s j + w) ∧
      o.2.1 = ((j * k : ℕ) : Time) ∧ o.2.2 = (((j + 1) * k : ℕ) : Time) := by
  classical
  simp only [tubeOf, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, and_true]
  constructor
  · rintro ⟨j, hj, p, hp, rfl⟩
    exact ⟨j, hj, hp, rfl, rfl⟩
  · rintro ⟨j, hj, hp, h1, h2⟩
    exact ⟨j, hj, o.1, hp, Prod.ext rfl (Prod.ext h1.symm h2.symm)⟩

lemma tubeOf_proper (k m w : ℕ) (s : ℕ → ℤ) : Proper (tubeOf k m w s) := by
  refine ⟨fun o ho => ?_, fun o ho o' ho' hne htag => ?_⟩
  · obtain ⟨j, -, -, h1, h2⟩ := mem_tubeOf.mp ho
    rw [h1, h2]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_right k (Nat.le_succ j))
  · obtain ⟨j, -, -, h1, h2⟩ := mem_tubeOf.mp ho
    obtain ⟨j', -, -, h1', h2'⟩ := mem_tubeOf.mp ho'
    rw [h1, h2, h1', h2']
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    rcases lt_trichotomy j j' with g | g | g
    · have : (((j + 1) * k : ℕ) : Time) ≤ ((j' * k : ℕ) : Time) :=
        Nat.cast_le.mpr (Nat.mul_le_mul_right k g)
      exact (lt_of_lt_of_le hx'.1 (hx.2.trans this)).false
    · subst g
      exact hne (Prod.ext htag (Prod.ext (h1.trans h1'.symm) (h2.trans h2'.symm)))
    · have : (((j' + 1) * k : ℕ) : Time) ≤ ((j * k : ℕ) : Time) :=
        Nat.cast_le.mpr (Nat.mul_le_mul_right k g)
      exact (lt_of_lt_of_le hx.1 (hx'.2.trans this)).false

lemma tubeOf_size (α : unitInterval) {k : ℕ} (hk : 0 < k) (m w : ℕ) (s : ℕ → ℤ) :
    size α (tubeOf k m w s) = m * ((2 * w + 1) * k) := by
  classical
  have e : (intensity α true : ℝ) + intensity α false = 1 := by
    simpa [Fintype.sum_bool] using intensity_sum α
  have pd : (↑(Finset.range m) : Set ℕ).PairwiseDisjoint fun j =>
      ((Finset.Icc (s j - w) (s j + w)) ×ˢ (Finset.univ : Finset Bool)).image
        fun p => ((p, ((j * k : ℕ) : Time), (((j + 1) * k : ℕ) : Time)) : Observation) := by
    intro j _ j' _ hne
    refine Finset.disjoint_left.mpr fun o ho ho' => hne ?_
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨p', -, hp'⟩ := Finset.mem_image.mp ho'
    have t : ((j' * k : ℕ) : Time) = ((j * k : ℕ) : Time) :=
      congrArg (fun o : Observation => o.2.1) hp'
    exact (Nat.eq_of_mul_eq_mul_right hk (Nat.cast_injective t)).symm
  have inner : ∀ j : ℕ, ∑ o ∈ ((Finset.Icc (s j - w) (s j + w)) ×ˢ (Finset.univ : Finset Bool)).image
      (fun p => ((p, ((j * k : ℕ) : Time), (((j + 1) * k : ℕ) : Time)) : Observation)),
      (intensity α o.1.2 : ℝ) * ((o.2.2 : ℝ) - o.2.1) = (2 * w + 1) * k := by
    intro j
    rw [Finset.sum_image fun p _ p' _ g => congrArg Prod.fst g, Finset.sum_product]
    simp only [Fintype.sum_bool]
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    have c : (s j + w + 1 - (s j - w)).toNat = 2 * w + 1 := by omega
    rw [c]
    push_cast
    linear_combination ((2 * (w : ℝ) + 1) * k) * e
  unfold size tubeOf
  rw [Finset.sum_biUnion pd, Finset.sum_congr rfl fun j _ => inner j, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

/-- A tube that holds the path in every segment covers its region. -/
lemma tubeOf_covered {x : ClockField} (hx : Clean x) {k m w : ℕ} (hk : 0 < k) (s : ℕ → ℤ)
    (g : Profile ℝ) (y : ℤ)
    (inside : ∀ p ∈ segSites (wordSeg d L ((m * k : ℕ) : Time) k x) g y
      (seg k ((m * k : ℕ) : Time)), p.1 ∈ Finset.Icc (s p.2 - w) (s p.2 + w)) :
    Covered (tubeOf k m w s) (region d L ((m * k : ℕ) : Time) x g y) := by
  classical
  have gx := keys_timed d L hx ((m * k : ℕ) : Time)
  intro o' ho' u h1 h2
  have ho := List.mem_toFinset.mp ho'
  have hu : 0 < u := lt_of_le_of_lt zero_le h1
  obtain ⟨lo, up⟩ := seg_spec hk hu
  have top : u ≤ ((m * k : ℕ) : Time) :=
    h2.trans (tube_le gx.1 g y (fun q hq => ((gx.2 q).mp hq).2.1.2) o' ho).2
  have hj : seg k u < m := by
    have t' : (u : ℝ) ≤ ((m * k : ℕ) : ℝ) := by exact_mod_cast top
    have : ((seg k u * k : ℕ) : ℝ) < ((m * k : ℕ) : ℝ) := lt_of_lt_of_le lo t'
    exact Nat.lt_of_mul_lt_mul_right (Nat.cast_lt.mp this)
  have hs := inside _ (tube_segs k _ g y _ o' ho u h1 h2)
  refine ⟨(o'.1, ((seg k u * k : ℕ) : Time), (((seg k u + 1) * k : ℕ) : Time)),
    mem_tubeOf.mpr ⟨seg k u, hj, hs, rfl, rfl⟩, rfl, ?_, ?_⟩
  · exact_mod_cast lo
  · exact_mod_cast up

end TetrominoDeposition.Cell.Extra
