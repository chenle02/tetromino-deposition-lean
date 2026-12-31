/-
Le Chen. The exterior model (row 4, unit 4D2): ring times of the C_L word and the exterior
launches of a regular record. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ExteriorModel.Merge
public import TetrominoDeposition.Ring.TwoChances.Levels

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring

open Graphical Confined Lift Crossing Exterior TwoChances

namespace ExteriorModel

/-! ### Ring times -/

section Jump

variable {M : ℕ} [NeZero M] {n : Counts}

/-- On a regular record the ring of rank j is at the time of the ring whose
prior count is j. -/
lemma jump_eq (hn : regular n) {i : ZMod M} {u : Time} (hu : ring n i.val u) :
    jump M n (prior (sites M n) u) = u := by
  apply IsLeast.csInf_eq
  constructor
  · simp only [Set.mem_ofPred_eq]
    rw [total_jump (i := i) hn hu]; omega
  · intro t ht
    simp only [Set.mem_ofPred_eq] at ht
    by_contra h
    exact absurd ht (not_lt.mpr (total_le_prior (L := M) hn (not_le.mp h)))

lemma jump_spec (hn : regular n) {j : ℕ} {t : Time} (hj : j < total (sites M n) t) :
    ∃ i : ZMod M, ring n i.val (jump M n j) ∧ prior (sites M n) (jump M n j) = j ∧
      jump M n j ≤ t := by
  obtain ⟨u, hut, i, hi, hp⟩ := jump_of_rank hn hj
  have e : jump M n j = u := by rw [← hp]; exact jump_eq hn hi
  rw [e]
  exact ⟨i, hi, hp, hut⟩

lemma jump_le_iff (hn : regular n) {j : ℕ} {r : Time} (hj : j < total (sites M n) r)
    (T : Time) : jump M n j ≤ T ↔ j < total (sites M n) T := by
  constructor
  · intro h
    obtain ⟨i, hi, hp, -⟩ := jump_spec hn hj
    have := total_mono M hn h
    rw [total_jump (i := i) hn hi, hp] at this
    omega
  · intro h
    obtain ⟨_, _, _, h'⟩ := jump_spec hn h
    exact h'

lemma jump_pos (hn : regular n) {j : ℕ} {r : Time} (hj : j < total (sites M n) r) :
    0 < jump M n j := by
  obtain ⟨i, hi, -, -⟩ := jump_spec hn hj
  exact hi.1

lemma jump_lt (hn : regular n) {j j' : ℕ} {r : Time} (hjj : j < j')
    (hj' : j' < total (sites M n) r) : jump M n j < jump M n j' := by
  have hj : j < total (sites M n) r := hjj.trans hj'
  by_contra h
  have h' := (jump_le_iff hn hj' (jump M n j)).mp (not_lt.mp h)
  obtain ⟨i, hi, hp, -⟩ := jump_spec hn hj
  rw [total_jump (i := i) hn hi, hp] at h'
  omega

end Jump

/-! ### The exterior launches -/

variable {L : ℕ} [NeZero L]

open scoped Classical in
/-- The exterior test on a letter of the C_L word. -/
def extP (L : ℕ) (a : Letter L) : Bool := decide (((a.1.val : ℕ) : ℤ) ∈ exterior L)

open scoped Classical in
/-- The interior test on a letter of the C_L word. -/
def intP (L : ℕ) (a : Letter L) : Bool := decide (((a.1.val : ℕ) : ℤ) ∉ exterior L)

/-- The launch of rank j. -/
def lch (L : ℕ) [NeZero L] (n : Counts) (k : Cell.Bits) (j : ℕ) : Background (2*L) :=
  (jump L n j, (lower (letter L n k j).1, (letter L n k j).2), true)

lemma launches_eq (r : Time) (n : Counts) (k : Cell.Bits) :
    launches L r n k =
      ((List.range (total (sites L n) r)).filter fun j => extP L (letter L n k j)).map
        (lch L n k) := rfl

lemma launches_congr {n : Counts} {r r' : Time} (h : total (sites L n) r = total (sites L n) r')
    (k : Cell.Bits) : launches L r n k = launches L r' n k := by
  rw [launches_eq, launches_eq, h]

lemma mem_launches {r : Time} {n : Counts} {k : Cell.Bits} {d : Background (2*L)}
    (hd : d ∈ launches L r n k) :
    ∃ j, j < total (sites L n) r ∧ extP L (letter L n k j) = true ∧ d = lch L n k j := by
  rw [launches_eq] at hd
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
  obtain ⟨hj1, hj2⟩ := List.mem_filter.mp hj
  exact ⟨j, List.mem_range.mp hj1, hj2, rfl⟩

lemma launches_flags (r : Time) (n : Counts) (k : Cell.Bits) :
    ∀ d ∈ launches L r n k, d.2.2 = true := by
  intro d hd
  obtain ⟨j, -, -, rfl⟩ := mem_launches hd
  rfl

lemma lower_notMem {i : ZMod L} (h : extP L (i, (default : Mark)) = true) :
    lower i ∉ arcs L := by
  simp only [extP, decide_eq_true_eq] at h
  simp only [arcs, mem_ofPred_eq, lower_val, not_not]
  exact h

/-- Note 1, the almost sure part: on a regular record the launches are fixed
outside the arcs, one-cell, and at positive times (note 2 for the order). -/
lemma launches_standing (hn : regular n) (r : Time) (k : Cell.Bits) :
    fixedOutside (arcs L) r (launches L r n k) ∧
      (∀ d ∈ launches L r n k, isCell d.2.1.2) ∧ ∀ d ∈ launches L r n k, 0 < d.1 := by
  refine ⟨⟨arcs_twin, ?_, ?_⟩, ?_, ?_⟩
  · rw [launches_eq, List.pairwise_map]
    refine (List.pairwise_lt_range.filter _).imp_of_mem ?_
    intro a b _ hb hab
    exact jump_lt hn hab (List.mem_range.mp (List.mem_filter.mp hb).1)
  · intro d hd
    obtain ⟨j, hj, he, rfl⟩ := mem_launches hd
    refine ⟨(jump_le_iff hn hj r).mpr hj, ?_⟩
    simp only [extP, decide_eq_true_eq] at he
    simp only [lch, arcs, mem_ofPred_eq, lower_val, not_not]
    exact he
  · intro d hd
    obtain ⟨j, -, -, rfl⟩ := mem_launches hd
    exact ⟨_, rfl⟩
  · intro d hd
    obtain ⟨j, hj, -, rfl⟩ := mem_launches hd
    exact jump_pos hn hj

/-- The launches through T are those of D through T (`upto`). -/
lemma upto_launches {n : Counts} (hn : regular n) {T r : Time} (hT : T ≤ r) (k : Cell.Bits) :
    upto (launches L r n k) T = launches L T n k := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (total_mono L hn hT)
  have h1 : ((List.range (total (sites L n) T)).filter fun j => extP L (letter L n k j)).filter
      ((fun d : Background (2*L) => decide (d.1 ≤ T)) ∘ lch L n k) =
      (List.range (total (sites L n) T)).filter fun j => extP L (letter L n k j) := by
    refine List.filter_eq_self.mpr fun j hj => ?_
    have hj' := List.mem_range.mp (List.mem_filter.mp hj).1
    simp [lch, (jump_le_iff hn hj' T).mpr hj']
  have h2 : (((List.range m).map (total (sites L n) T + ·)).filter
      fun j => extP L (letter L n k j)).filter
      ((fun d : Background (2*L) => decide (d.1 ≤ T)) ∘ lch L n k) = [] := by
    refine List.filter_eq_nil_iff.mpr fun j hj => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hj).1
    have ha' := List.mem_range.mp ha
    have hr : total (sites L n) T + a < total (sites L n) r := by omega
    have := (jump_le_iff hn hr T).not.mpr (by omega)
    simp [lch, this]
  rw [upto, launches_eq, launches_eq, hm, List.range_add, List.filter_append, List.map_append,
    List.filter_append, List.filter_map, List.filter_map, h1, h2, List.map_nil, List.append_nil]

/-- The launches at the last cut. -/
lemma cut_launches {n : Counts} {T u s : Time} (h : Cut L n T u s) (hn : regular n)
    {i : ZMod L} (hi : ring n i.val u) (k : Cell.Bits) :
    launches L T n k = launches L s n k ++
      (if extP L (i, Cell.cell (k (i.val, Function.leftLim (n i.val) u))) then
        [(u, (lower i, Cell.cell (k (i.val, Function.leftLim (n i.val) u))), true)] else []) := by
  have hl := h.letter_eq hn hi k
  have hj : jump L n (total (sites L n) s) = u := by rw [← h.prior_eq hn]; exact jump_eq hn hi
  rw [ExteriorModel.launches_eq, ExteriorModel.launches_eq, h.total_eq hn hi, List.range_succ,
    List.filter_append, List.map_append]
  congr 1
  rw [List.filter_singleton, hl]
  cases hc : extP L (i, Cell.cell (k (i.val, Function.leftLim (n i.val) u)))
  · simp
  · simp [lch, hl, hj]

/-- The launches read only the exterior lines. -/
lemma launches_rst {n : Counts} (hn : regular n) (k : Cell.Bits) (T : Time) :
    launches L T n k = launches L T (rst (exterior L) n) (rstB (exterior L) k) := by
  have hr := rst_regular (exterior L) hn
  induction hk : total (sites L n) T using Nat.strong_induction_on generalizing T with
  | _ m ih =>
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · have h0 : total (sites L (rst (exterior L) n)) T = 0 :=
      Nat.eq_zero_of_le_zero ((total_rst_le _ n T).trans hk.le)
    simp [ExteriorModel.launches_eq, hk, h0]
  · obtain ⟨u, s, hcut, i, hi⟩ := last_cut hn (hk ▸ hpos)
    have hcut' := cut_rst hcut (exterior L)
    have hlt : total (sites L n) s < m := by rw [← hk, hcut.total_eq hn hi]; omega
    rw [cut_launches hcut hn hi, ih _ hlt s rfl]
    by_cases hiA : ((i.val : ℕ) : ℤ) ∈ exterior L
    · have hi' : ring (rst (exterior L) n) i.val u := by unfold ring; rw [rst_in hiA]; exact hi
      rw [cut_launches hcut' hr hi']
      simp only [rstB, ite_eq_left hiA, rst_in hiA]
    · have hx : extP L (i, Cell.cell (k (i.val, Function.leftLim (n i.val) u))) = false := by
        simpa [extP] using hiA
      rw [hx]
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      apply launches_congr
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [sites]
      rw [← hcut'.after j, hcut'.before j]
      by_cases hj : ((j.val : ℕ) : ℤ) ∈ exterior L
      · rw [rst_in hj]
        have hne : ((j.val : ℕ) : ℤ) ≠ ((i.val : ℕ) : ℤ) := fun h => hiA (h ▸ hj)
        exact ((hn _).2.2.2.2 u hi |>.2 _ hne).symm
      · rw [rst_out hj, leftLim_zero]

/-- Two regular records with the same exterior lines have the same launches. -/
lemma launches_ext {n m : Counts} (hn : regular n) (hm : regular m) {k k' : Cell.Bits}
    (he : ∀ z ∈ exterior L, n z = m z) (hk : ∀ p : ℤ × ℕ, p.1 ∈ exterior L → k p = k' p)
    (T : Time) : launches L T n k = launches L T m k' := by
  rw [launches_rst hn, launches_rst hm]
  have e1 : rst (exterior L) n = rst (exterior L) m := by
    funext z
    by_cases hz : z ∈ exterior L
    · rw [rst_in hz, rst_in hz, he z hz]
    · rw [rst_out hz, rst_out hz]
  have e2 : rstB (exterior L) k = rstB (exterior L) k' := by
    funext p
    by_cases hp : p.1 ∈ exterior L
    · simp [rstB, hp, hk p hp]
    · simp [rstB, hp]
  rw [e1, e2]

/-! ### Exterior letters of the doubled word -/

omit [NeZero L] in
lemma ext_add_L (x : ℤ) : x + L ∈ exterior L ↔ x ∈ exterior L := by
  simp only [exterior, mem_ofPred_eq]
  rw [← arc_add_one, ← arc_add_zero]
  tauto

lemma fixedGroup_lch (n : Counts) (k : Cell.Bits) (j : ℕ) :
    fixedGroup (lch L n k j) = doubled [letter L n k j] := by
  simp [fixedGroup, lch, doubled, duplicate]

/-- The duplicated groups of the launches are the doubled exterior letters. -/
lemma launches_flatMap (T : Time) (n : Counts) (k : Cell.Bits) :
    (launches L T n k).flatMap fixedGroup = doubled ((word L n k T).filter (extP L)) := by
  have key : ∀ l : List ℕ, l.flatMap (fun j => doubled [letter L n k j]) =
      doubled (l.map (letter L n k)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.map_cons, ih]; simp [doubled]
  rw [ExteriorModel.launches_eq, word, List.filter_map, List.flatMap_map]
  simp only [fixedGroup_lch]
  exact key _

lemma part_doubled (w : List (Letter L)) :
    part L (doubled w) = doubled (w.filter (extP L)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hu : (((twin (lower a.1)).val : ℕ) : ℤ) = (((lower a.1).val : ℕ) : ℤ) + L := by
      rw [upper_val, lower_val]; push_cast; ring
    have e : part L (doubled (a :: w)) =
        part L [(lower a.1, a.2), (twin (lower a.1), a.2)] ++ part L (doubled w) := by
      simp only [part, doubled, List.flatMap_cons, List.filter_append]
    rw [e, ih]
    by_cases ha : (((a.1.val : ℕ) : ℤ)) ∈ exterior L
    · have h2 : (((twin (lower a.1)).val : ℕ) : ℤ) ∈ exterior L := by
        rw [hu, ext_add_L, lower_val]; exact ha
      have h1 : (((lower a.1).val : ℕ) : ℤ) ∈ exterior L := by rw [lower_val]; exact ha
      have hx : extP L a = true := by simpa [extP] using ha
      have hp : part L [(lower a.1, a.2), (twin (lower a.1), a.2)] =
          [(lower a.1, a.2), (twin (lower a.1), a.2)] := by
        simp [part, h1, h2, -ZMod.natCast_val]
      rw [hp]
      simp [doubled, hx]
    · have h2 : (((twin (lower a.1)).val : ℕ) : ℤ) ∉ exterior L := by
        rw [hu, ext_add_L, lower_val]; exact ha
      have h1 : (((lower a.1).val : ℕ) : ℤ) ∉ exterior L := by rw [lower_val]; exact ha
      have hx : extP L a = false := by simpa [extP] using ha
      have hp : part L [(lower a.1, a.2), (twin (lower a.1), a.2)] = [] := by
        simp [part, h1, h2, -ZMod.natCast_val]
      rw [hp]
      simp [doubled, hx]

end ExteriorModel

end TetrominoDeposition.Ring
