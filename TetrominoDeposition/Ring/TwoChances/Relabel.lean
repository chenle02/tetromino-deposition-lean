/-
Le Chen. Two chances (row 4, unit 4F): relabelling the lines of a record and restricting a
record to a set of lines, read through the ring word. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.TwoChances.Arcs
public import TetrominoDeposition.Ring.ConfinedLaw.Relabel
public import TetrominoDeposition.Ring.Lift.Last
public import TetrominoDeposition.Ring.Ranks

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring

open Graphical Confined Lift Crossing Exterior

namespace TwoChances

variable {M : ℕ} [NeZero M]

/-! ### Relabelling the sites -/

lemma total_perm (c : SiteCounts M) (τ : Equiv.Perm (ZMod M)) (t : Time) :
    total (fun i => c (τ i)) t = total c t :=
  Equiv.sum_comp τ (fun i => c i t)

lemma state_perm (c : SiteCounts M) (τ : Equiv.Perm (ZMod M)) (k : ℕ) (i : ZMod M) :
    stateAt (fun i => c (τ i)) k i = stateAt c k (τ i) := by
  simp only [stateAt, total_perm]

lemma anchor_perm (c : SiteCounts M) (τ : Equiv.Perm (ZMod M)) (k : ℕ)
    (h : τ.symm 0 = 0 ∨ ∃ i, uniqueAt (fun i => stateAt c k i < stateAt c (k+1) i) i) :
    anchor (fun i => c (τ i)) k = τ.symm (anchor c k) := by
  unfold anchor
  simp only [state_perm]
  by_cases hu : ∃ i, uniqueAt (fun i => stateAt c k i < stateAt c (k+1) i) i
  · obtain ⟨i, hi⟩ := hu
    rw [pick_eq _ _ hi]
    refine pick_eq _ _ ⟨by simpa using hi.1, fun j hj => ?_⟩
    have := hi.2 (τ j) hj
    rw [← this]; simp
  · have h0 := h.resolve_right hu
    have hu' : ¬ ∃ i, uniqueAt (fun i => stateAt c k (τ i) < stateAt c (k+1) (τ i)) i := by
      rintro ⟨i, hi⟩
      refine hu ⟨τ i, hi.1, fun j hj => ?_⟩
      have := hi.2 (τ.symm j) (by simpa using hj)
      rw [← this]; simp
    unfold pick
    rw [dite_eq_right hu, dite_eq_right hu', h0]

/-- On a regular record every rank below the total has a unique jumping site. -/
lemma anchor_unique {n : Counts} (hn : regular n) {k : ℕ} {T : Time}
    (hk : k < total (sites M n) T) :
    ∃ i, uniqueAt (fun i => stateAt (sites M n) k i < stateAt (sites M n) (k+1) i) i := by
  obtain ⟨u, -, i, hf, rfl⟩ := jump_of_rank hn hk
  obtain ⟨s, _, hs⟩ := earlier_vector M hn hf.1
  have e : total (sites M n) s = prior (sites M n) u := Finset.sum_congr rfl fun b _ => hs b
  have eq (b : ZMod M) : stateAt (sites M n) (prior (sites M n) u) b =
      Cell.openCount (sites M n b) u := by rw [← e, state_read hn, hs]
  refine ⟨i, ?_, ?_⟩
  · dsimp only
    rw [eq, ← total_jump (i:=i) hn hf, state_read hn, vector_jump (i:=i) hn hf]
    simp
  · intro b hb
    rw [eq, ← total_jump (i:=i) hn hf, state_read hn, vector_jump (i:=i) hn hf] at hb
    by_contra hne
    simp [Ne.symm hne] at hb

omit [NeZero M] in
lemma sites_perm (σ : Equiv.Perm ℤ) (τ : Equiv.Perm (ZMod M))
    (hστ : ∀ i : ZMod M, σ ((i.val : ℕ) : ℤ) = (((τ i).val : ℕ) : ℤ)) (n : Counts) :
    sites M (reCounts σ n) = fun i => sites M n (τ i) := by
  funext i
  simp only [sites, reCounts, Function.comp_apply, hστ]

lemma letter_perm (σ : Equiv.Perm ℤ) (τ : Equiv.Perm (ZMod M))
    (hστ : ∀ i : ZMod M, σ ((i.val : ℕ) : ℤ) = (((τ i).val : ℕ) : ℤ)) (n : Counts)
    (b : Cell.Bits) (k : ℕ)
    (hA : ∀ j ≤ k, anchor (sites M (reCounts σ n)) j = τ.symm (anchor (sites M n) j)) :
    letter M (reCounts σ n) (reBits σ b) k =
      (τ.symm (letter M n b k).1, (letter M n b k).2) := by
  simp only [letter, colourRanks, readRow]
  have he : earlier (fun j => (((anchor (sites M (reCounts σ n)) j).val : ℕ) : ℤ)) k =
      earlier (fun j => (((anchor (sites M n) j).val : ℕ) : ℤ)) k := by
    unfold earlier
    congr 1
    apply Finset.filter_congr
    intro j hj
    dsimp only
    rw [hA j (Finset.mem_range.mp hj).le, hA k le_rfl]
    simp only [Nat.cast_inj]
    constructor
    · intro h
      have := ZMod.val_injective M h
      exact τ.symm.injective this ▸ rfl
    · intro h; rw [ZMod.val_injective M h]
  rw [he, hA k le_rfl]
  simp only [reBits, hστ, Equiv.apply_symm_apply]

lemma word_perm (σ : Equiv.Perm ℤ) (τ : Equiv.Perm (ZMod M))
    (hστ : ∀ i : ZMod M, σ ((i.val : ℕ) : ℤ) = (((τ i).val : ℕ) : ℤ)) (n : Counts)
    (b : Cell.Bits) (T : Time)
    (hA : ∀ k < total (sites M n) T,
      anchor (sites M (reCounts σ n)) k = τ.symm (anchor (sites M n) k)) :
    word M (reCounts σ n) (reBits σ b) T =
      (word M n b T).map (fun ℓ => (τ.symm ℓ.1, ℓ.2)) := by
  have ht : total (sites M (reCounts σ n)) T = total (sites M n) T := by
    rw [sites_perm σ τ hστ, total_perm]
  simp only [word, ht, List.map_map]
  apply List.map_congr_left
  intro k hk
  exact letter_perm σ τ hστ n b k (fun j hj => hA j (lt_of_le_of_lt hj (List.mem_range.mp hk)))

lemma anchor_perm_regular (σ : Equiv.Perm ℤ) (τ : Equiv.Perm (ZMod M))
    (hστ : ∀ i : ZMod M, σ ((i.val : ℕ) : ℤ) = (((τ i).val : ℕ) : ℤ)) {n : Counts}
    (hn : regular n) (T : Time) :
    ∀ k < total (sites M n) T,
      anchor (sites M (reCounts σ n)) k = τ.symm (anchor (sites M n) k) := by
  intro k hk
  rw [sites_perm σ τ hστ]
  exact anchor_perm _ τ k (Or.inr (anchor_unique hn hk))

/-- A permutation of the lines that acts on 0, …, M−1 as τ does on the sites. -/
def linePerm (M : ℕ) [NeZero M] (τ : ZMod M → ZMod M) (hτ : Function.Involutive τ) :
    Equiv.Perm ℤ :=
  Function.Involutive.toPerm
    (fun z => if 0 ≤ z ∧ z < M then (((τ (z : ZMod M)).val : ℕ) : ℤ) else z) (by
      intro z
      by_cases hz : 0 ≤ z ∧ z < M
      · have h1 : 0 ≤ (((τ (z : ZMod M)).val : ℕ) : ℤ) ∧ (((τ (z : ZMod M)).val : ℕ) : ℤ) < M :=
          ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩
        simp only [ite_eq_left hz, ite_eq_left h1, Int.cast_natCast, ZMod.natCast_zmod_val, hτ _]
        have : ((z : ZMod M)).val = z.toNat := by
          rw [← Int.toNat_of_nonneg hz.1] at *
          simp only [Int.cast_natCast, ZMod.val_natCast]
          exact Nat.mod_eq_of_lt (by omega)
        rw [this]; omega
      · simp only [ite_eq_right hz])

lemma linePerm_val (τ : ZMod M → ZMod M) (hτ : Function.Involutive τ) (i : ZMod M) :
    linePerm M τ hτ ((i.val : ℕ) : ℤ) = (((τ i).val : ℕ) : ℤ) := by
  have h : 0 ≤ ((i.val : ℕ) : ℤ) ∧ ((i.val : ℕ) : ℤ) < M :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩
  simp only [linePerm, Function.Involutive.coe_toPerm, ite_eq_left h, Int.cast_natCast,
    ZMod.natCast_zmod_val]

/-! ### Restricting a record to a set of lines -/

open scoped Classical in
/-- Keep the lines in A and silence the others. -/
def rst (A : Set ℤ) (n : Counts) : Counts := fun z => if z ∈ A then n z else fun _ => 0

open scoped Classical in
/-- Keep the bits of the lines in A. -/
def rstB (A : Set ℤ) (b : Cell.Bits) : Cell.Bits := fun p => if p.1 ∈ A then b p else false

lemma rst_in {A : Set ℤ} {n : Counts} {z : ℤ} (h : z ∈ A) : rst A n z = n z := by
  classical
  simp [rst, h]

lemma rst_out {A : Set ℤ} {n : Counts} {z : ℤ} (h : z ∉ A) : rst A n z = fun _ => 0 := by
  classical
  simp [rst, h]

lemma leftLim_zero (t : Time) : Function.leftLim (fun _ : Time => (0 : ℕ)) t = 0 :=
  Nat.eq_zero_of_le_zero ((show Monotone (fun _ : Time => (0 : ℕ)) from monotone_const).leftLim_le le_rfl)

lemma rst_regular (A : Set ℤ) {n : Counts} (hn : regular n) : regular (rst A n) := by
  intro a
  by_cases ha : a ∈ A
  · obtain ⟨h0, hm, hc, hf, hj⟩ := hn a
    have hr : ∀ t, ring (rst A n) a t ↔ ring n a t := by
      intro t; simp only [ring, rst_in ha]
    rw [rst_in ha]
    refine ⟨h0, hm, hc, fun T => by simpa only [hr] using hf T,
      fun t ht => ⟨(hj t ((hr t).mp ht)).1, fun a' ha' => ?_⟩⟩
    by_cases h' : a' ∈ A
    · rw [rst_in h']; exact (hj t ((hr t).mp ht)).2 a' ha'
    · rw [rst_out h', leftLim_zero]
  · have hz := rst_out (n := n) ha
    have hr : ∀ t, ¬ ring (rst A n) a t := by
      intro t h
      unfold ring at h
      rw [hz, leftLim_zero] at h
      exact lt_irrefl 0 h.2
    refine ⟨by rw [hz], by rw [hz]; exact monotone_const, by rw [hz]; exact IsCadlag.const,
      fun T => (Set.finite_empty).subset fun t ht => (hr t ht.2).elim,
      fun t ht => (hr t ht).elim⟩

lemma total_rst_le (A : Set ℤ) (n : Counts) (T : Time) :
    total (sites M (rst A n)) T ≤ total (sites M n) T := by
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [sites]
  by_cases h : ((i.val : ℕ) : ℤ) ∈ A
  · rw [rst_in h]
  · rw [rst_out h]; exact Nat.zero_le _

lemma cut_rst {n : Counts} {T u s : Time} (h : Cut M n T u s) (A : Set ℤ) :
    Cut M (rst A n) T u s := by
  refine ⟨h.lt, h.le, fun i => ?_, fun i => ?_⟩
  · by_cases hi : ((i.val : ℕ) : ℤ) ∈ A
    · rw [rst_in hi]; exact h.before i
    · rw [rst_out hi, leftLim_zero]
  · by_cases hi : ((i.val : ℕ) : ℤ) ∈ A
    · rw [rst_in hi]; exact h.after i
    · rw [rst_out hi]

/-- The letters at lines of A are read from the restricted record. -/
lemma rst_word (A : Set ℤ) {n : Counts} (hn : regular n) {α : Type*}
    (E : Letter M → List α) (hE : ∀ ℓ : Letter M, ((ℓ.1.val : ℕ) : ℤ) ∉ A → E ℓ = [])
    (b : Cell.Bits) (T : Time) :
    (word M n b T).flatMap E = (word M (rst A n) (rstB A b) T).flatMap E := by
  have hr := rst_regular A hn
  induction hk : total (sites M n) T using Nat.strong_induction_on generalizing T with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · have h0 : total (sites M (rst A n)) T = 0 :=
      Nat.eq_zero_of_le_zero ((total_rst_le A n T).trans hk.le)
    simp [word, hk, h0]
  · obtain ⟨u, s, hcut, i, hi⟩ := last_cut hn (hk ▸ hpos)
    have hcut' := cut_rst hcut A
    have hlt : total (sites M n) s < k := by rw [← hk, hcut.total_eq hn hi]; omega
    rw [hcut.word_eq hn hi]
    by_cases hiA : ((i.val : ℕ) : ℤ) ∈ A
    · have hi' : ring (rst A n) i.val u := by unfold ring; rw [rst_in hiA]; exact hi
      rw [hcut'.word_eq hr hi', List.flatMap_append, List.flatMap_append, ih _ hlt s rfl]
      simp only [rstB, ite_eq_left hiA, rst_in hiA]
    · rw [List.flatMap_append, List.flatMap_singleton, hE _ hiA, List.append_nil,
        ih _ hlt s rfl]
      have ht : total (sites M (rst A n)) T = total (sites M (rst A n)) s := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [sites]
        rw [← hcut'.after j, hcut'.before j]
        by_cases hj : ((j.val : ℕ) : ℤ) ∈ A
        · rw [rst_in hj]
          have hne : ((j.val : ℕ) : ℤ) ≠ ((i.val : ℕ) : ℤ) := fun h => hiA (h ▸ hj)
          exact (hn _).2.2.2.2 u hi |>.2 _ hne
        · rw [rst_out hj, leftLim_zero]
      simp only [word, ht]

end TwoChances

end TetrominoDeposition.Ring
