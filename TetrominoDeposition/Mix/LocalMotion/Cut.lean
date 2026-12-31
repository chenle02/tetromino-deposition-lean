/-
Le Chen. Motion test: the clocks and the noise rebuilt from a box. Outside
the box nothing rings and the noise is zero. The rings are those of the true clocks in the box,
so the rebuilt clocks are good, and the two inputs agree in the sense of `Transfer`.
-/
module

public import TetrominoDeposition.Mix.LocalMotion.Transfer
public import TetrominoDeposition.Mix.LocalTarget

@[expose] public section
noncomputable section

open Function Set Filter Topology

namespace TetrominoDeposition.Mix.LocalMotion

open Graphical (Counts Time ring regular good chain)

/-- The rings seen in the box, zero elsewhere. -/
def cutCounts (Z : Set ℤ) (A B : Time) (n : Counts) : Counts := by
  classical
  exact fun z t => if z ∈ Z then n z (clampTime A B t) - n z A else 0

/-- The increments of the noise seen in the box, zero elsewhere. -/
def cutNoise (Z : Set ℤ) (A B : Time) (w : Noise) : Noise := by
  classical
  exact fun z t => if z ∈ Z then w z (clampTime A B t) - w z A else 0

variable {Z : Set ℤ} {A B : Time} {n : Counts} {w : Noise} {z : ℤ} {v : Time}

lemma clamp_below (hAB : A ≤ B) (h : v ≤ A) : clampTime A B v = A := by
  rw [clampTime, max_eq_left h, min_eq_left hAB]

lemma clamp_in (h : A ≤ v) (h' : v ≤ B) : clampTime A B v = v := by
  rw [clampTime, max_eq_right h, min_eq_left h']

lemma clamp_above (h : B ≤ v) : clampTime A B v = B := by
  rw [clampTime, min_eq_right (h.trans (le_max_right _ _))]

lemma clamp_ge (hAB : A ≤ B) (v : Time) : A ≤ clampTime A B v :=
  le_min (le_max_left _ _) hAB

lemma clamp_continuous (A B : Time) : Continuous (clampTime A B) := by
  unfold clampTime; fun_prop

lemma clamp_monotone (A B : Time) : Monotone (clampTime A B) := fun _ _ h =>
  min_le_min_right _ (max_le_max_left _ h)

/-- As `clamp_cadlag` of Mix/LocalSwap.lean. -/
lemma clamp_cadlag {E : Type*} [TopologicalSpace E] {f : Time → E} (hf : IsCadlag f)
    (hAB : A ≤ B) : IsCadlag fun t => f (clampTime A B t) := by
  refine ⟨fun t => ?_,fun t => ?_⟩
  · change Tendsto _ (𝓝[>] t) (𝓝 (f (clampTime A B t)))
    rcases lt_or_ge t A with h | h
    · rw [clamp_below hAB h.le]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT h] with s hs
      rw [clamp_below hAB hs.2.le]
    rcases lt_or_ge t B with h' | h'
    · rw [clamp_in h h'.le]
      have c : Tendsto f (𝓝[>] t) (𝓝 (f t)) := hf.1 t
      refine c.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT h'] with s hs
      rw [clamp_in (h.trans hs.1.le) hs.2.le]
    · rw [clamp_above h']
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [clamp_above (h'.trans (le_of_lt hs))]
  · rcases le_or_gt t A with h | h
    · refine ⟨f A,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [clamp_below hAB ((le_of_lt hs).trans h)]
    rcases le_or_gt t B with h' | h'
    · obtain ⟨l,hl⟩ := hf.2 t
      refine ⟨l,hl.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT h] with s hs
      rw [clamp_in hs.1.le (hs.2.le.trans h')]
    · refine ⟨f B,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT h'] with s hs
      rw [clamp_above hs.1.le]

lemma cutCounts_in (hz : z ∈ Z) (t : Time) :
    cutCounts Z A B n z t = n z (clampTime A B t) - n z A := by simp [cutCounts, hz]

lemma cutCounts_out (hz : z ∉ Z) (t : Time) : cutCounts Z A B n z t = 0 := by
  simp [cutCounts, hz]

lemma cutNoise_in (hz : z ∈ Z) (t : Time) :
    cutNoise Z A B w z t = w z (clampTime A B t) - w z A := by simp [cutNoise, hz]

lemma cutNoise_out (hz : z ∉ Z) (t : Time) : cutNoise Z A B w z t = 0 := by
  simp [cutNoise, hz]

/-- A function that is constant just before v has this value as its left limit there. -/
lemma left_const {E : Type*} [TopologicalSpace E] [T2Space E] {f : Time → E} {a : Time} {c : E}
    (h : a < v) (hf : ∀ s ∈ Ioo a v, f s = c) : leftLim f v = c := by
  have := nhdsLT_neBot_of_exists_lt ⟨a, h⟩
  refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT h] with s hs using (hf s hs).symm

/-- Left limits of the rebuilt clocks inside the box. -/
lemma cut_left (hn : regular n) (hz : z ∈ Z) (hv : v ∈ Ioc A B) :
    leftLim (cutCounts Z A B n z) v = leftLim (n z) v - n z A := by
  have ne := nhdsLT_neBot_of_exists_lt ⟨A, hv.1⟩
  have h := (hn z).2.1.tendsto_leftLim v
  rw [nhds_discrete, tendsto_pure] at h
  refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [h, Ioo_mem_nhdsLT hv.1] with s hs hs'
  rw [cutCounts_in hz, clamp_in hs'.1.le (hs'.2.le.trans hv.2), hs]

/-- The rings of the rebuilt clocks are the rings in the box. -/
lemma cut_ring (hAB : A ≤ B) (hn : regular n) :
    ring (cutCounts Z A B n) z v ↔ z ∈ Z ∧ v ∈ Ioc A B ∧ ring n z v := by
  by_cases hz : z ∈ Z
  swap
  · have e : cutCounts Z A B n z = fun _ => 0 := funext (cutCounts_out hz)
    refine ⟨fun h => ?_, fun h => absurd h.1 hz⟩
    have h1 := h.2
    rw [e] at h1
    exact absurd h1 (Nat.not_lt_zero _)
  by_cases hv : v ∈ Ioc A B
  · have h1 := (hn z).2.1.le_leftLim hv.1
    unfold ring
    rw [cut_left hn hz hv, cutCounts_in hz, clamp_in hv.1.le hv.2]
    constructor
    · rintro ⟨h0, h2⟩
      exact ⟨hz, hv, h0, by omega⟩
    · rintro ⟨-, -, h0, h2⟩
      exact ⟨h0, by omega⟩
  · refine ⟨fun h => ?_, fun h => absurd h.2.1 hv⟩
    exfalso
    obtain ⟨h0, h1⟩ := h
    rcases le_or_gt v A with h2 | h2
    · rw [left_const (c := 0) h0 fun s hs => ?_, cutCounts_in hz, clamp_below hAB h2] at h1
      · simp at h1
      · rw [cutCounts_in hz, clamp_below hAB (hs.2.le.trans h2), Nat.sub_self]
    · have h3 : B < v := lt_of_not_ge fun h => hv ⟨h2, h⟩
      rw [left_const (c := n z B - n z A) h3 fun s hs => ?_, cutCounts_in hz,
        clamp_above h3.le] at h1
      · exact lt_irrefl _ h1
      · rw [cutCounts_in hz, clamp_above hs.1.le]

lemma cut_regular (hAB : A ≤ B) (hn : regular n) : regular (cutCounts Z A B n) := by
  intro z
  by_cases hz : z ∈ Z
  swap
  · have e : cutCounts Z A B n z = fun _ => 0 := funext (cutCounts_out hz)
    have no (t : Time) : ¬ ring (cutCounts Z A B n) z t := fun h =>
      hz ((cut_ring hAB hn).mp h).1
    refine ⟨cutCounts_out hz 0, by rw [e]; exact monotone_const, by
      rw [e]; exact continuous_const.isCadlag, fun T => ?_, fun t h => (no t h).elim⟩
    exact (finite_empty).subset fun t h => no t h.2
  have hm := (hn z).2.1
  have mono : Monotone (cutCounts Z A B n z) := fun s t h => by
    rw [cutCounts_in hz, cutCounts_in hz]
    exact Nat.sub_le_sub_right (hm (clamp_monotone A B h)) _
  refine ⟨by rw [cutCounts_in hz, clamp_below hAB (show (0 : Time) ≤ A from A.2),
    Nat.sub_self], mono, ?_,
    fun T => ((hn z).2.2.2.1 T).subset fun t h => ⟨h.1, ((cut_ring hAB hn).mp h.2).2.2⟩, ?_⟩
  · have e : cutCounts Z A B n z = fun t => n z (clampTime A B t) - n z A :=
      funext (cutCounts_in hz)
    rw [e]
    exact (clamp_cadlag (hn z).2.2.1 hAB).continuous_comp (g := fun k : ℕ => k - n z A)
      continuous_of_discreteTopology
  · intro t ht
    obtain ⟨-, hv, hr⟩ := (cut_ring hAB hn).mp ht
    obtain ⟨h1, h2⟩ := (hn z).2.2.2.2 t hr
    have h3 := hm.le_leftLim hv.1
    refine ⟨by rw [cut_left hn hz hv, cutCounts_in hz, clamp_in hv.1.le hv.2]; omega, ?_⟩
    intro z' hne
    by_cases hz' : z' ∈ Z
    · rw [cut_left hn hz' hv, cutCounts_in hz', clamp_in hv.1.le hv.2, h2 z' hne]
    · have e : cutCounts Z A B n z' = fun _ => 0 := funext (cutCounts_out hz')
      rw [e]
      exact (left_const hv.1 fun _ _ => rfl).symm

lemma cut_chain (hAB : A ≤ B) (hn : regular n) (s : Time) : ∀ (k : ℕ) (x : ℤ) (E : Set Time),
    chain (cutCounts Z A B n) s k x E → chain n s k x E
  | 0, _, _ => id
  | k + 1, x, E => by
    rintro ⟨t, ht, j, hj, hr, c, hc, h⟩
    exact ⟨t, ht, j, hj, ((cut_ring hAB hn).mp hr).2.2, c, hc, cut_chain hAB hn s k _ _ h⟩

theorem cut_good (hAB : A ≤ B) (hn : good n) : good (cutCounts Z A B n) :=
  ⟨cut_regular hAB hn.1, fun s t hst x => by
    obtain ⟨k, hk⟩ := hn.2 s t hst x
    exact ⟨k, fun h => hk (cut_chain hAB hn.1 s _ _ _ h)⟩⟩

lemma cutNoise_cadlag (hAB : A ≤ B) (hw : ∀ i, IsCadlag (w i)) (z : ℤ) :
    IsCadlag (cutNoise Z A B w z) := by
  by_cases hz : z ∈ Z
  · have e : cutNoise Z A B w z = fun t => w z (clampTime A B t) - w z A :=
      funext (cutNoise_in hz)
    rw [e]
    exact (clamp_cadlag (hw z) hAB).continuous_comp (g := fun x : ℝ => x - w z A) (by fun_prop)
  · have e : cutNoise Z A B w z = fun _ => 0 := funext (cutNoise_out hz)
    rw [e]
    exact continuous_const.isCadlag

/-- The rebuilt input agrees with the true one wherever the box sees all sites. -/
theorem cut_agree (hAB : A ≤ B) (hn : regular n) (w : Noise) {o : ℤ} {D : ℕ}
    (hZ : ∀ z : ℤ, |z - o| ≤ D → z ∈ Z) :
    Agree o D A B n (cutCounts Z A B n) w (cutNoise Z A B w) := by
  intro z hz
  refine ⟨fun v hv => ?_, fun s hs => ?_⟩
  · rw [cut_ring hAB hn]
    exact ⟨fun h => ⟨hZ z hz, hv, h⟩, fun h => h.2.2⟩
  · rw [cutNoise_in (hZ z hz), cutNoise_in (hZ z hz), clamp_in hs.1 hs.2, clamp_below hAB le_rfl]
    ring

end TetrominoDeposition.Mix.LocalMotion
