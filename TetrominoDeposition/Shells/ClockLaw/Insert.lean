/-
Le Chen. One added launch, and events read from a region moved to time zero. Book, Chapter
16 and L:tt-association.
-/
module

public import TetrominoDeposition.Shells.ClockLaw.Separate
public import TetrominoDeposition.Cell.InsertTarget

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Fresh

open Cell (AxisZ RecordZ Tag Horizon ClockField)
open Diameter (Region)

/-- One launch added at time u on the tag p. -/
def add (p : Tag) (u : ℝ≥0) (y : RecordZ) : RecordZ :=
  fun q t => y q t + if p = q ∧ u ≤ t then 1 else 0

lemma store_insert (p : Tag) (u : ℝ≥0) (x : ClockField) :
    Cell.storeField (Cell.insertAt p u x) = add p u (Cell.storeField x) := by
  funext q t
  simp only [Cell.storeField, Cell.insertAt, add]
  split_ifs <;> simp

variable {p : Tag} {u : ℝ≥0} {y : RecordZ}

lemma add_other {q : Tag} (h : p ≠ q) : add p u y q = y q := by
  funext t
  simp [add, h]

lemma add_mono (hy : Simple y) (q : Tag) : Monotone (add p u y q) := by
  intro s t hst
  have h := (hy.channel q).mono hst
  unfold add
  split_ifs with h1 h2
  · omega
  · exact absurd ⟨h1.1, h1.2.trans hst⟩ h2
  · omega
  · omega

lemma add_jump (hy : Simple y) (hu : 0 < u) (q : Tag) (t : ℝ≥0) :
    Jump (add p u y) q t ↔ Jump y q t ∨ (t = u ∧ q = p) := by
  by_cases hq : p = q
  swap
  · simp [Jump, add_other hq, Ne.symm hq]
  subst hq
  have hm := (hy.channel p).mono
  rcases lt_trichotomy t u with h | h | h
  · simp only [h.ne, false_and, or_false]
    refine and_congr_right fun ht => jump_congr (add_mono hy p) hm ht fun s _ hs => ?_
    simp [add, not_le.mpr h, not_le.mpr (hs.trans h)]
  · subst h
    simp only [and_self, or_true, iff_true]
    refine ⟨hu, fun s hs => ?_⟩
    have := hm hs.le
    simp only [add, true_and, le_refl, not_le.mpr hs, ite_true, ite_false]
    omega
  · simp only [h.ne', false_and, or_false]
    refine and_congr_right fun _ => jump_congr (add_mono hy p) hm h fun s h1 h2 => ?_
    simp only [add, true_and, h1, h1.trans h2.le, ite_true]
    ring

lemma add_simple (hy : Simple y) (hu : 0 < u) (hn : ∀ q, ¬ Jump y q u) : Simple (add p u y) := by
  refine ⟨fun q => ?_, fun q r t hq hr => ?_, fun q T => ?_⟩
  · by_cases hq : p = q
    swap
    · rw [add_other hq]; exact hy.channel q
    subst hq
    have hc := hy.channel p
    refine ⟨by simp [add, hc.zero, not_le.mpr hu], add_mono hy p, fun t => ?_, fun t ht => ?_⟩
    · rcases lt_or_ge t u with h | h
      · filter_upwards [hc.right t, Ioo_mem_nhdsGT h] with s hs hm
        simp [add, not_le.mpr h, not_le.mpr hm.2, hs]
      · filter_upwards [hc.right t, self_mem_nhdsWithin] with s hs hm
        simp [add, h, h.trans (le_of_lt hm), hs]
    · rcases lt_trichotomy t u with h | h | h
      · filter_upwards [hc.left t ht, self_mem_nhdsWithin] with s hs hm
        have hm' : s < u := lt_trans hm h
        simpa [add, not_le.mpr h, not_le.mpr hm'] using hs
      · subst h
        rcases hc.jump_or ht with ⟨h1, -⟩ | ⟨-, h1⟩
        · exact absurd ⟨ht, h1⟩ (hn p)
        · filter_upwards [h1, self_mem_nhdsWithin] with s hs hm
          have hm' : ¬ t ≤ s := not_le.mpr hm
          right
          simp [add, hm', hs]
      · filter_upwards [hc.left t ht, Ioo_mem_nhdsLT h] with s hs hm
        simp only [add, true_and, h.le, hm.1.le, ite_true]
        omega
  · rw [add_jump hy hu] at hq hr
    rcases hq with hq | hq <;> rcases hr with hr | hr
    · exact hy.apart q r t hq hr
    · exact absurd (hr.1 ▸ hq) (hn q)
    · exact absurd (hq.1 ▸ hr) (hn r)
    · exact hq.2.trans hr.2.symm
  · refine ((hy.finite q T).union (finite_singleton u)).subset ?_
    rintro t ⟨hT, hj⟩
    rcases (add_jump hy hu q t).mp hj with h | h
    · exact .inl ⟨hT, h⟩
    · exact .inr h.1

/-- The times of all launches of a half are countable. -/
lemma Simple.countable (hy : Simple y) : {t | ∃ q, Jump y q t}.Countable := by
  have h : {t | ∃ q, Jump y q t} ⊆ ⋃ q : Tag, ⋃ n : ℕ, {t | t ≤ (n : ℝ≥0) ∧ Jump y q t} := by
    rintro t ⟨q, hq⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact mem_iUnion₂.mpr ⟨q, n, hn, hq⟩
  exact Set.Countable.mono h
    (countable_iUnion fun q => countable_iUnion fun n : ℕ => (hy.finite q n).countable)

/-- The reader that moves the time lo to zero, as given by `AxisShift`. -/
def Moves (lo : ℝ) (S : AxisZ → AxisZ) : Prop :=
  ∀ X, RegularAxis X → RegularAxis (S X) ∧
    ∀ t z, Launch (S X) t z ↔ t ≠ 0 ∧ Launch X (t - lo) z

variable {D : Region} {S : AxisZ → AxisZ} {E : Set AxisZ} {X Y : AxisZ}

lemma launch_pos (hX : RegularAxis X) {t : ℝ} (ht : 0 < t) (z : Tag) :
    Launch X t z ↔ Jump X.1 z t.toNNReal := by rw [launch_jump hX, ite_eq_left ht]

lemma launch_nonpos (hX : RegularAxis X) {t : ℝ} (ht : t ≤ 0) (z : Tag) :
    Launch X t z ↔ Jump X.2 z (-t).toNNReal := by rw [launch_jump hX, ite_eq_right (not_lt.mpr ht)]

/-- A local event sees only launches of the first half in the window. -/
lemma moved_local (hS : Moves D.lo S) (hE : D.Local fun X => X ∈ E) (hX : RegularAxis X)
    (hY : RegularAxis Y) (h : ∀ z : Tag, z.1 ∈ D.sites → ∀ t : ℝ≥0, t ≤ (D.hi - D.lo).toNNReal →
      (Jump X.1 z t ↔ Jump Y.1 z t)) : S X ∈ E ↔ S Y ∈ E := by
  refine iff_of_eq (hE _ _ (hS X hX).1 (hS Y hY).1 fun t ht z hz => ?_)
  rw [(hS X hX).2, (hS Y hY).2]
  refine and_congr_right fun _ => ?_
  rcases (sub_nonneg.mpr ht.1).eq_or_lt with h0 | h0
  · rw [← h0, launch_nonpos hX le_rfl, launch_nonpos hY le_rfl]
    simp [Jump]
  · rw [launch_pos hX h0, launch_pos hY h0]
    exact h z hz _ (Real.toNNReal_le_toNNReal (by linarith [ht.2]))

/-- One launch added in the window raises an increasing event. The time that
moves to zero is excepted, since the reader omits it. -/
lemma moved_up (hS : Moves D.lo S) (hE : D.Increasing E) (hX : RegularAxis X)
    (hY : RegularAxis Y) (h2 : Y.2 = X.2) (hu : 0 < u) (hT : (u : ℝ) < D.hi - D.lo)
    (h0 : (u : ℝ) ≠ -D.lo) (hp : p.1 ∈ D.sites) (hn : ∀ q, ¬ Jump X.1 q u)
    (h1 : ∀ q t, Jump Y.1 q t ↔ Jump X.1 q t ∨ (t = u ∧ q = p)) (hX' : S X ∈ E) : S Y ∈ E := by
  have hu' : (0:ℝ) < u := hu
  refine hE _ _ (hS X hX).1 (hS Y hY).1 (u + D.lo) ⟨by linarith, by linarith⟩ p hp
    (fun q hq => ?_) (fun s q => ?_) hX'
  · have h3 := ((hS X hX).2 _ _).mp hq
    rw [add_sub_cancel_right, launch_pos hX hu', Real.toNNReal_coe] at h3
    exact hn q h3.2
  · rw [(hS X hX).2, (hS Y hY).2]
    have hs0 : s = u + D.lo → s ≠ 0 := fun h h' => h0 (by linarith)
    rcases lt_or_ge 0 (s - D.lo) with h3 | h3
    · rw [launch_pos hX h3, launch_pos hY h3, h1]
      have e : (s - D.lo).toNNReal = u ↔ s = u + D.lo := by
        rw [Real.toNNReal_eq_iff_eq_coe hu.ne']
        constructor <;> intro h <;> linarith
      rw [e]
      tauto
    · rw [launch_nonpos hX h3, launch_nonpos hY h3, h2]
      have e : s ≠ u + D.lo := fun h => by linarith
      tauto

end TetrominoDeposition.Shells.Fresh
