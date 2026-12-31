/-
Le Chen. Proof: a path through m consecutive windows splits into m paths,
and one of them passes a given cut. The record of a window inside a slab is read from the
slab.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusTarget
import TetrominoDeposition.Cell.PhysicalModulusCuts
import TetrominoDeposition.Cell.PhysicalModulusSlab
import TetrominoDeposition.Cell.CutRoute
import TetrominoDeposition.Cell.JoinRoute
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.PathMotion

open Graphical Cell
open Cell.PhysicalModulus (modOrdCut_of_route modOrdCut_unique_at modSlab_through_resume
  modSlab_through_stopped route_empty_window)

/-- The record of a smaller window is read from the record of the slab. -/
lemma slab_slab {n : Counts} (hn : ∀ i, Monotone (n i)) (b : Marks) {w D u v : Time}
    (huv : u ≤ v) (hv : v ≤ D) :
    modSlab (modSlab n b w (w+D)).1 (modSlab n b w (w+D)).2 u v = modSlab n b (w+u) (w+v) := by
  have hR : ∀ i, Monotone ((resumeAt w (n, b)).1 i) := fun i s t hst =>
    Nat.sub_le_sub_right (hn i (add_le_add_right hst w)) _
  have h₀ : modSlab n b w (w+D) =
      stopped (resumeAt w (n, b)).1 (resumeAt w (n, b)).2 D := by
    have h := modSlab_through_resume hn b w 0 D bot_le
    rw [add_zero] at h
    rw [h]
    unfold modSlab
    apply Prod.ext
    · funext i t
      simp [resumeAt, stopped]
    · funext p
      simp [resumeAt, stopped]
  rw [modSlab_through_resume hn b w u v huv, modSlab_through_stopped hR _ u v D hv, h₀]

variable {n : Counts} {bm : Bits} {ts : ℕ → Time} {m : ℕ} {x y z p q a d : ℤ}

/-- The path from w m to w 0 through the windows (ts i, ts (i+1)], with k i launches in each. -/
def Chain (n : Counts) (b : Marks) (ts : ℕ → Time) (m : ℕ) (w k : ℕ → ℤ) : Prop :=
  ∀ i < m, ∃ l, Route n b (ts i) (w (i+1)) (Ioc (ts i) (ts (i+1))) l (w i) (k i)

lemma chain_snoc {b : Marks} {w k : ℕ → ℤ} (h : Chain n b ts m w k) {l : List ℤ}
    (ht : Route n b (ts m) y (Ioc (ts m) (ts (m+1))) l (w m) d) :
    ∃ w' k' : ℕ → ℤ, (∀ i ≤ m, w' i = w i) ∧ w' (m+1) = y ∧ (∀ i < m, k' i = k i) ∧ k' m = d ∧
      Chain n b ts (m+1) w' k' := by
  have hw : ∀ i ≤ m, Function.update w (m+1) y i = w i := fun i hi =>
    Function.update_of_ne (by omega) _ _
  have hk : ∀ i < m, Function.update k m d i = k i := fun i hi =>
    Function.update_of_ne (by omega) _ _
  refine ⟨Function.update w (m+1) y, Function.update k m d, hw, Function.update_self _ _ _, hk,
    Function.update_self _ _ _, fun i hi => ?_⟩
  rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hi
  · rw [hw i le_rfl, Function.update_self, Function.update_self]
    exact ⟨l, ht⟩
  · rw [hw i hi.le, hw (i+1) hi, hk i hi]
    exact h i hi

/-- A path through m windows is a chain. -/
lemma route_chain (hts : Monotone ts) (m : ℕ) {cs : List ℤ}
    (h : Route n (marks bm) (ts 0) y (Ioc (ts 0) (ts m)) cs x q) :
    ∃ w k : ℕ → ℤ, w 0 = x ∧ w m = y ∧ ∑ i ∈ Finset.range m, k i = q ∧
      Chain n (marks bm) ts m w k := by
  induction m generalizing cs y q with
  | zero =>
    obtain ⟨-, rfl, rfl⟩ := route_empty_window (Ioc_self (ts 0)) h
    exact ⟨fun _ => _, fun _ => 0, rfl, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ m ih =>
    obtain ⟨z, l, e, a, d, hl, he, -, rfl⟩ :=
      cut_route (hts (Nat.zero_le m)) (hts m.le_succ) h
    obtain ⟨w, k, h₀, rfl, hs, hc⟩ := ih he
    obtain ⟨w', k', hw, hy, hk, hd, hc'⟩ := chain_snoc hc hl
    refine ⟨w', k', (hw 0 (Nat.zero_le _)).trans h₀, hy, ?_, hc'⟩
    rw [Finset.sum_range_succ, hd, ← hs,
      Finset.sum_congr rfl fun i hi => hk i (Finset.mem_range.1 hi)]

/-- One of the paths of the chain passes a given ordinary cut of the whole path. -/
theorem chain_cut (hts : Monotone ts) (m : ℕ) (hm : 0 < m) {cs : List ℤ} {u : Time}
    (h₀ : ts 0 ≤ u) (hu : u ≤ ts m)
    (h : modOrdCut n (marks bm) (ts 0) (ts m) cs x y q u p) :
    ∃ w k : ℕ → ℤ, w 0 = x ∧ w m = y ∧ ∑ i ∈ Finset.range m, k i = q ∧
      Chain n (marks bm) ts m w k ∧ ∃ j < m, ts j ≤ u ∧ u ≤ ts (j+1) ∧ ∃ l,
        Route n (marks bm) (ts j) (w (j+1)) (Ioc (ts j) (ts (j+1))) l (w j) (k j) ∧
        modOrdCut n (marks bm) (ts j) (ts (j+1)) l (w j) (w (j+1)) (k j) u p := by
  induction m generalizing cs y q with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ m ih =>
    have hr : Route n (marks bm) (ts 0) y (Ioc (ts 0) (ts (m+1))) cs x q := by
      obtain ⟨l, es, dB, dA, hl, he, rfl, rfl⟩ := h
      exact join_route h₀ hu hl he
    obtain ⟨z, l, e, a, d, hl, he, rfl, rfl⟩ :=
      cut_route (hts (Nat.zero_le m)) (hts m.le_succ) hr
    have hsum : ∀ {w k k' : ℕ → ℤ}, ∑ i ∈ Finset.range m, k i = a → (∀ i < m, k' i = k i) →
        k' m = d → ∑ i ∈ Finset.range (m+1), k' i = a + d := by
      intro w k k' hs hk hd
      rw [Finset.sum_range_succ, hd, ← hs,
        Finset.sum_congr rfl fun i hi => hk i (Finset.mem_range.1 hi)]
    rcases le_total (ts m) u with hmu | hum
    · -- the cut is in the last window
      obtain ⟨p', l', es', dB', dA', hl', he', hcs, hq⟩ := modOrdCut_of_route hmu hu hl
      obtain rfl : p' = p := modOrdCut_unique_at ⟨l', es' ++ e, dB', a + dA', hl',
        join_route (hts (Nat.zero_le m)) hmu he' he,
        by rw [hcs, List.append_assoc], by rw [hq]; ring⟩ h
      obtain ⟨w, k, hx, rfl, hs, hc⟩ := route_chain hts m he
      obtain ⟨w', k', hw, hy, hk, hd, hc'⟩ := chain_snoc hc hl
      refine ⟨w', k', (hw 0 (Nat.zero_le _)).trans hx, hy, hsum (w := w) hs hk hd, hc', m,
        m.lt_succ_self, hmu, hu, l, ?_⟩
      rw [hy, hd, hw m le_rfl]
      exact ⟨hl, l', es', dB', dA', hl', he', hcs, hq⟩
    · -- the cut is before it
      obtain ⟨p', l', es', dB', dA', hl', he', hcs, hq⟩ := modOrdCut_of_route h₀ hum he
      obtain rfl : p' = p := modOrdCut_unique_at ⟨l ++ l', es', dB' + d, dA',
        join_route hum (hts m.le_succ) hl hl', he',
        by rw [hcs, List.append_assoc], by rw [hq]; ring⟩ h
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · -- one window only: the cut is at its start
        obtain rfl : ts 0 = u := le_antisymm h₀ hum
        obtain ⟨w, k, hx, rfl, hs, hc⟩ := route_chain hts 0 he
        obtain ⟨w', k', hw, hy, hk, hd, hc'⟩ := chain_snoc hc hl
        obtain ⟨p₂, h₂⟩ := modOrdCut_of_route le_rfl hu hl
        obtain ⟨l₂, es₂, dB₂, dA₂, hl₂, he₂, hcs₂, hq₂⟩ := h₂
        obtain rfl : p₂ = p' := modOrdCut_unique_at ⟨l₂, es₂ ++ e, dB₂, a + dA₂, hl₂,
          join_route le_rfl le_rfl he₂ he,
          by rw [hcs₂, List.append_assoc], by rw [hq₂]; ring⟩ h
        refine ⟨w', k', (hw 0 le_rfl).trans hx, hy, hsum (w := w) hs hk hd, hc', 0,
          Nat.zero_lt_one, le_rfl, hu, l, ?_⟩
        rw [hy, hd, hw 0 le_rfl]
        exact ⟨hl, l₂, es₂, dB₂, dA₂, hl₂, he₂, hcs₂, hq₂⟩
      · obtain ⟨w, k, hx, rfl, hs, hc, j, hj, h₁, h₂, l₃, hl₃, hcut⟩ :=
          ih hm' hum ⟨l', es', dB', dA', hl', he', hcs, hq⟩
        obtain ⟨w', k', hw, hy, hk, hd, hc'⟩ := chain_snoc hc hl
        refine ⟨w', k', (hw 0 (Nat.zero_le _)).trans hx, hy, hsum (w := w) hs hk hd, hc', j,
          hj.trans m.lt_succ_self, h₁, h₂, l₃, ?_⟩
        rw [hw j hj.le, hw (j+1) hj, hk j hj]
        exact ⟨hl₃, hcut⟩

/-- The way from the cut to the end of the chain, piece by piece. -/
lemma cut_sum (w : ℕ → ℝ) (p : ℝ) {j m : ℕ} (hj : j < m) :
    |p - w m| ≤ ∑ i ∈ Finset.range m, if i = j then |p - w (j+1)| else |w i - w (i+1)| := by
  induction m with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
    rw [Finset.sum_range_succ]
    rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj
    · rw [ite_eq_left rfl]
      refine le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => ?_)
      split_ifs <;> exact abs_nonneg _
    · rw [ite_eq_right hj.ne']
      exact (abs_sub_le _ (w m) _).trans (add_le_add_left (ih hj) _)

end TetrominoDeposition.Mix.PathMotion
