/-
Le Chen. I5, Chapter 20. Port of SQ1 Q6e, Chapter 20, with moves of reward 3/4. Adapts
Cell/PowerRate{Word,Tube,Gain}.
-/
module

public import TetrominoDeposition.Cell.PowerRateClosure
public import TetrominoDeposition.Sh.UprightRate.DisjointBasic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Gain

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

namespace Upper

open Cell Cell.Competition Cell.Extra Function BarTest

def readRow (z : Letter) (g : Profile ℝ) (y : ℤ) : ℝ :=
  if y = z.1 then
    if z.2 then max (g y + 1) (max (g (y-1) + 3/4) (g (y+1) + 3/4)) else g y + 1
  else g y

lemma readRow_eq : readRow = paidRow := by
  funext z g y
  simp only [readRow, paidRow, step_cell, add_zero, sub_eq_add_neg]
  split
  next he => rw [he]
  next => rfl

def pathBelow (z : Letter) (g : Profile ℝ) (y : ℤ) : ℤ :=
  if y = z.1 ∧ z.2 = true then
    if max (g (y - 1) + 3/4) (g (y + 1) + 3/4) ≤ g y + 1 then y
    else if g (y + 1) ≤ g (y - 1) then y - 1 else y + 1
  else y

/-- The number of marked letters of a marked word (latest first) on the path of
the unmarked word into y, from the heights h. -/
def extras : List (Letter × Bool) → Profile ℝ → ℤ → ℕ
  | [], _, _ => 0
  | (z, true) :: M, h, y => extras M h y + if z.1 = y then 1 else 0
  | (z, false) :: M, h, y => extras M h (pathBelow z ((keptOf M).foldr readRow h) y)

/-- One old letter: a surplus at the site below it is a surplus above it. -/
lemma row_below (z : Letter) (g f : Profile ℝ) (y : ℤ) (c : ℝ)
    (hf : g (pathBelow z g y) + c ≤ f (pathBelow z g y)) : readRow z g y + c ≤ readRow z f y := by
  unfold pathBelow at hf
  unfold readRow
  by_cases hy : y = z.1
  · by_cases hz : z.2 = true
    · rw [ite_eq_left ⟨hy, hz⟩] at hf
      rw [ite_eq_left hy, ite_eq_left hy, ite_eq_left hz, ite_eq_left hz]
      by_cases h1 : max (g (y - 1) + 3/4) (g (y + 1) + 3/4) ≤ g y + 1
      · rw [ite_eq_left h1] at hf
        rw [max_eq_left h1]
        exact le_trans (by linarith) (le_max_left _ _)
      · rw [ite_eq_right h1] at hf
        rw [not_le] at h1
        rw [max_eq_right h1.le]
        by_cases h2 : g (y + 1) ≤ g (y - 1)
        · rw [ite_eq_left h2] at hf
          rw [max_eq_left (add_le_add_left h2 (3/4))]
          exact le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
        · rw [ite_eq_right h2] at hf
          rw [not_le] at h2
          rw [max_eq_right (add_le_add_left h2.le (3/4))]
          exact le_trans (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
    · rw [ite_eq_right (fun h => hz h.2)] at hf
      rw [ite_eq_left hy, ite_eq_left hy, ite_eq_right hz, ite_eq_right hz]
      linarith
  · rw [ite_eq_right (fun h => hy h.1)] at hf
    rw [ite_eq_right hy, ite_eq_right hy]
    exact hf

/-- One extra letter gains one at its site and loses nothing elsewhere. -/
lemma row_extra (z : Letter) (f : Profile ℝ) (y : ℤ) :
    f y + (if z.1 = y then (1 : ℝ) else 0) ≤ readRow z f y := by
  unfold readRow
  by_cases hy : y = z.1
  · rw [ite_eq_left hy.symm, ite_eq_left hy]
    by_cases hz : z.2 = true
    · rw [ite_eq_left hz]
      exact le_max_left _ _
    · rw [ite_eq_right hz]
  · rw [ite_eq_right (fun h => hy h.symm), ite_eq_right hy, add_zero]

/-- The height with the extra letters is at least the old height plus the
number of extra letters on the old path. -/
theorem fold_extras (M : List (Letter × Bool)) (h : Profile ℝ) (y : ℤ) :
    (keptOf M).foldr readRow h y + extras M h y ≤ (allOf M).foldr readRow h y := by
  induction M generalizing y with
  | nil => simp [keptOf, allOf, extras]
  | cons a M ih =>
    obtain ⟨z, e⟩ := a
    cases e with
    | true =>
      have hk : keptOf ((z, true) :: M) = keptOf M := by simp [keptOf]
      have ha : allOf ((z, true) :: M) = z :: allOf M := rfl
      rw [hk, ha, List.foldr_cons, extras]
      refine le_trans ?_ (row_extra z _ y)
      have := ih y
      push_cast
      split_ifs <;> linarith
    | false =>
      have hk : keptOf ((z, false) :: M) = z :: keptOf M := by simp [keptOf]
      have ha : allOf ((z, false) :: M) = z :: allOf M := rfl
      rw [hk, ha, List.foldr_cons, List.foldr_cons, extras]
      exact row_below z _ _ y _ (ih _)

/-! ### The old path -/

/-- The site at the bottom of the path of a word (latest first) into y, from
the heights h. -/
def pathEnd : List Letter → Profile ℝ → ℤ → ℤ
  | [], _, y => y
  | z :: W, h, y => pathEnd W h (pathBelow z (W.foldr readRow h) y)

/-- A surplus at the bottom of the path is a surplus at its top. -/
theorem fold_transfer (W : List Letter) (g f : Profile ℝ) (y : ℤ) (c : ℝ)
    (hf : g (pathEnd W g y) + c ≤ f (pathEnd W g y)) :
    W.foldr readRow g y + c ≤ W.foldr readRow f y := by
  induction W generalizing y with
  | nil => exact hf
  | cons z W ih => exact row_below z _ _ y c (ih _ hf)

/-- The path of a word passes through the path of its later part. -/
lemma pathEnd_append (U V : List Letter) (h : Profile ℝ) (y : ℤ) :
    pathEnd (U ++ V) h y = pathEnd V h (pathEnd U (V.foldr readRow h) y) := by
  induction U generalizing y with
  | nil => rfl
  | cons z U ih =>
    rw [List.cons_append, pathEnd, pathEnd, List.foldr_append, ih]

lemma pathBelow_near (z : Letter) (g : Profile ℝ) (y : ℤ) : |pathBelow z g y - y| ≤ 1 := by
  unfold pathBelow
  split_ifs <;> simp

lemma pathEnd_near (W : List Letter) (h : Profile ℝ) (y : ℤ) :
    |pathEnd W h y - y| ≤ W.length := by
  induction W generalizing y with
  | nil => simp [pathEnd]
  | cons z W ih =>
    have h1 := ih (pathBelow z (W.foldr readRow h) y)
    have h2 := pathBelow_near z (W.foldr readRow h) y
    rw [pathEnd, List.length_cons]
    rw [abs_le] at h1 h2 ⊢
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

def tubeL : List (Letter × Time) → Profile ℝ → ℤ → Time → List Observation
  | [], _, y, u => cols y 0 u
  | q :: Q, h, y, u =>
      cols y q.2 u ++ tubeL Q h (pathBelow q.1 ((Q.map Prod.fst).foldr readRow h) y) q.2

/-- The sites of the path of a word into y. -/
def pathSites : List Letter → Profile ℝ → ℤ → List ℤ
  | [], _, y => [y]
  | z :: W, h, y => y :: pathSites W h (pathBelow z (W.foldr readRow h) y)

variable {Q : List (Letter × Time)} {u v : Time}

lemma tube_sites (Q : List (Letter × Time)) (h : Profile ℝ) (y : ℤ) (u : Time) :
    ∀ o ∈ tubeL Q h y u, o.1.1 ∈ pathSites (Q.map Prod.fst) h y := by
  induction Q generalizing y u with
  | nil =>
    intro o ho
    simp only [tubeL, cols, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> simp [pathSites]
  | cons q Q ih =>
    intro o ho
    simp only [tubeL, List.mem_append] at ho
    rcases ho with ho | ho
    · simp only [cols, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> simp [pathSites]
    · simp only [List.map_cons, pathSites, List.mem_cons]
      exact Or.inr (ih _ _ o ho)

lemma tube_le (hQ : Q.Pairwise fun a b => b.2 < a.2) (h : Profile ℝ) (y : ℤ)
    (hu : ∀ q ∈ Q, q.2 ≤ u) : ∀ o ∈ tubeL Q h y u, o.2.1 ≤ o.2.2 ∧ o.2.2 ≤ u := by
  induction Q generalizing y u with
  | nil =>
    intro o ho
    simp only [tubeL, cols, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> exact ⟨zero_le, le_rfl⟩
  | cons q Q ih =>
    intro o ho
    rw [List.pairwise_cons] at hQ
    simp only [tubeL, List.mem_append] at ho
    have hq := hu q (by simp)
    rcases ho with ho | ho
    · simp only [cols, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> exact ⟨hq, le_rfl⟩
    · obtain ⟨a, b⟩ := ih hQ.2 _ (fun q' hq' => (hQ.1 q' hq').le) o ho
      exact ⟨a, b.trans hq⟩

lemma tube_lower (hQ : Q.Pairwise fun a b => b.2 < a.2) (pos : ∀ q ∈ Q, 0 < q.2)
    (h : Profile ℝ) (y : ℤ) (hu : ∀ q ∈ Q, q.2 < u) (u0 : 0 < u) :
    ∀ o ∈ tubeL Q h y u, o.2.1 < u := by
  induction Q generalizing y u with
  | nil =>
    intro o ho
    simp only [tubeL, cols, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> exact u0
  | cons q Q ih =>
    intro o ho
    rw [List.pairwise_cons] at hQ
    simp only [tubeL, List.mem_append] at ho
    have hq := hu q (by simp)
    rcases ho with ho | ho
    · simp only [cols, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> exact hq
    · exact (ih hQ.2 (fun q' hq' => pos q' (by simp [hq'])) _ (fun q' hq' => hQ.1 q' hq')
        (pos q (by simp)) o ho).trans hq

lemma tube_nodup (hQ : Q.Pairwise fun a b => b.2 < a.2) (pos : ∀ q ∈ Q, 0 < q.2)
    (h : Profile ℝ) (y : ℤ) (u : Time) : (tubeL Q h y u).Nodup := by
  induction Q generalizing y u with
  | nil => simp [tubeL, cols]
  | cons q Q ih =>
    rw [List.pairwise_cons] at hQ
    have pos' : ∀ q' ∈ Q, 0 < q'.2 := fun q' hq' => pos q' (by simp [hq'])
    simp only [tubeL]
    refine List.Nodup.append (by simp [cols]) (ih hQ.2 pos' _ _) ?_
    intro o ho ho'
    have lt := tube_lower hQ.2 pos' h _ (fun q' hq' => hQ.1 q' hq') (pos q (by simp)) o ho'
    simp only [cols, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> exact lt_irrefl _ lt

lemma tube_apart (hQ : Q.Pairwise fun a b => b.2 < a.2) (h : Profile ℝ) (y : ℤ)
    (hu : ∀ q ∈ Q, q.2 ≤ u) : (tubeL Q h y u).Pairwise Apart := by
  induction Q generalizing y u with
  | nil => simp [tubeL, cols, Apart]
  | cons q Q ih =>
    rw [List.pairwise_cons] at hQ
    have hu' : ∀ q' ∈ Q, q'.2 ≤ q.2 := fun q' hq' => (hQ.1 q' hq').le
    simp only [tubeL]
    refine List.pairwise_append.mpr ⟨by simp [cols, Apart], ih hQ.2 _ hu', ?_⟩
    intro o ho o' ho' _
    have le := (tube_le hQ.2 h _ hu' o' ho').2
    simp only [cols, List.mem_cons, List.not_mem_nil, or_false] at ho
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have h1 : q.2 < x := by rcases ho with rfl | rfl <;> exact hx.1
    exact (lt_of_lt_of_le h1 (hx'.2.trans le)).false

lemma tube_size (α : unitInterval) (Q : List (Letter × Time)) (h : Profile ℝ) (y : ℤ) (u : Time) :
    ((tubeL Q h y u).map fun o => (intensity α o.1.2 : ℝ) * ((o.2.2 : ℝ) - o.2.1)).sum = u := by
  have e : (intensity α true : ℝ) + intensity α false = 1 := by
    simpa [Fintype.sum_bool] using intensity_sum α
  induction Q generalizing y u with
  | nil =>
    simp only [tubeL, cols, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      NNReal.coe_zero, sub_zero, add_zero]
    linear_combination (u : ℝ) * e
  | cons q Q ih =>
    simp only [tubeL, List.map_append, List.sum_append, ih, cols, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    linear_combination ((u : ℝ) - q.2) * e

lemma tube_hit (hQ : Q.Pairwise fun a b => b.2 < a.2) (h : Profile ℝ) (y : ℤ) (u : Time)
    (p : Tag) (hv : ∀ q ∈ Q, q.2 < v) :
    (tubeL Q h y u).countP (fun o => hit o ((p, v), true)) ≤ if p.1 = y then 1 else 0 := by
  cases Q with
  | nil => exact cols_hit y 0 u v p
  | cons q Q =>
    rw [List.pairwise_cons] at hQ
    simp only [tubeL, List.countP_append]
    have z : (tubeL Q h (pathBelow q.1 ((Q.map Prod.fst).foldr readRow h) y) q.2).countP
        (fun o => hit o ((p, v), true)) = 0 := by
      refine List.countP_eq_zero.mpr fun o ho => ?_
      have le := (tube_le hQ.2 h _ (fun q' hq' => (hQ.1 q' hq').le) o ho).2
      have lt := hv q (by simp)
      simp only [hit, decide_eq_true_eq, not_and, not_le]
      intro _ _ _
      exact lt_of_le_of_lt le lt
    rw [z, add_zero]
    exact cols_hit y q.2 u v p

/-- The marked launches in the region of the old path are counted by `extras`. -/
theorem tube_extras {R : List ((Letter × Time) × Bool)}
    (hR : R.Pairwise fun a b => b.1.2 < a.1.2) (h : Profile ℝ) (y : ℤ)
    (hu : ∀ r ∈ R, r.1.2 ≤ u) :
    ((tubeL (old R) h y u).map fun o => R.countP (hit o)).sum ≤ extras (mk R) h y := by
  induction R generalizing y u with
  | nil => simp [old, tubeL, cols, Competition.mk, extras]
  | cons r R ih =>
    obtain ⟨q, m⟩ := r
    rw [List.pairwise_cons] at hR
    have hu' : ∀ r ∈ R, r.1.2 ≤ q.2 := fun r hr => (hR.1 r hr).le
    cases m with
    | false =>
      have e1 : old ((q, false) :: R) = q :: old R := by simp [old]
      have e2 : mk ((q, false) :: R) = (q.1, false) :: mk R := rfl
      have c : ∀ o, ((q, false) :: R).countP (hit o) = R.countP (hit o) := by
        intro o
        simp [hit]
      rw [e1, e2]
      simp only [tubeL, extras, List.map_append, List.sum_append, c, mk_kept]
      have z : ((cols y q.2 u).map fun o => R.countP (hit o)).sum = 0 := by
        have z' : ∀ e : Bool, R.countP (hit ((y, e), q.2, u)) = 0 := by
          intro e
          refine List.countP_eq_zero.mpr fun r hr => ?_
          simp only [hit, decide_eq_true_eq, not_and, not_le]
          intro _ _ g
          exact absurd (hR.1 r hr) (not_lt.mpr g.le)
        simp [cols, z']
      rw [z, zero_add]
      exact ih hR.2 _ hu'
    | true =>
      have e1 : old ((q, true) :: R) = old R := by simp [old]
      have e2 : mk ((q, true) :: R) = (q.1, true) :: mk R := rfl
      have c : ∀ o, ((q, true) :: R).countP (hit o) =
          R.countP (hit o) + if hit o ((q.1, q.2), true) then 1 else 0 := by
        intro o
        rw [List.countP_cons]
      rw [e1, e2]
      simp only [extras, c, List.sum_map_add, sum_ite]
      refine add_le_add (ih hR.2 y fun r hr => (hu' r hr).trans (hu (q, true) (by simp))) ?_
      exact tube_hit (old_desc hR.2) h y u q.1 fun q' hq' => hR.1 _ (mem_old.mp hq')

variable (d : ℤ) (L : ℕ) {x x' a : ClockField}

open scoped Classical in
/-- The region of the old path into y up to the horizon. -/
def region (T : Time) (x : ClockField) (h : Profile ℝ) (y : ℤ) : Finset Observation :=
  (tubeL (keysTimed d L x T) h y T).toFinset

/-- The launches of a on the old path are counted by `extras`. -/
theorem path_gain (hx : Clean x) (ha : Clean a) (hx' : Clean (x + a))
    (apart : ∀ p q v, leftLim (x p) v < x p v → ¬ leftLim (a q) v < a q v)
    (T : Time) (h : Profile ℝ) (y : ℤ)
    (hin : ∀ i ∈ pathSites (wordAt d L T x) h y, i ∈ Finset.Ico d (d + L)) :
    count (region d L T x h y) a ≤ extras (Competition.marked d L T x (x + a)) h y := by
  classical
  have xm : ∀ p, Monotone (x p) := fun p => (hx.2 p.2 p.1).2.1
  have am : ∀ p, Monotone (a p) := fun p => (ha.2 p.2 p.1).2.1
  have hr : ∀ i e v, ring (fun j => x (j, e)) i v → ring (fun j => (x + a) (j, e)) i v :=
    fun i e v g => (ring_sum xm am i e v).mpr (Or.inl g)
  have gx := keys_timed d L hx T
  have gx' := keys_timed d L hx' T
  have hR : (timed d L T x (x + a)).Pairwise fun r r' => r'.1.2 < r.1.2 :=
    List.pairwise_map.mpr gx'.1
  have hu : ∀ r ∈ timed d L T x (x + a), r.1.2 ≤ T := by
    intro r hr'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr'
    exact ((gx'.2 q).mp hq).2.1.2
  have main := tube_extras hR h y hu
  rw [timed_old d L hx hx' T hr, timed_mk] at main
  refine le_trans ?_ main
  unfold count region
  rw [List.sum_toFinset _ (tube_nodup gx.1 (fun q hq => ((gx.2 q).mp hq).2.1.1) h y T)]
  refine list_sum_le _ _ _ fun o ho => ?_
  exact box_count d L ha hx' xm apart (hin _ (tube_sites _ h y T o ho))
    (tube_le gx.1 h y (fun q hq => ((gx.2 q).mp hq).2.1.2) o ho).2

/-! ### The region -/

lemma region_proper (hx : Clean x) (T : Time) (h : Profile ℝ) (y : ℤ) :
    Proper (region d L T x h y) := by
  classical
  have gx := keys_timed d L hx T
  have hu : ∀ q ∈ keysTimed d L x T, q.2 ≤ T := fun q hq => ((gx.2 q).mp hq).2.1.2
  have : Std.Symm Apart := ⟨fun o o' g e => (g e.symm).symm⟩
  refine ⟨fun o ho => (tube_le gx.1 h y hu o (List.mem_toFinset.mp ho)).1,
    fun o ho o' ho' hne htag => ?_⟩
  exact (tube_apart gx.1 h y hu).forall (List.mem_toFinset.mp ho) (List.mem_toFinset.mp ho')
    hne htag

lemma region_size (hx : Clean x) (α : unitInterval) (T : Time) (h : Profile ℝ) (y : ℤ) :
    size α (region d L T x h y) = T := by
  classical
  have gx := keys_timed d L hx T
  unfold size region
  rw [List.sum_toFinset _ (tube_nodup gx.1 (fun q hq => ((gx.2 q).mp hq).2.1.1) h y T)]
  exact tube_size α _ h y T

variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {N' : Ω' → Counts} {B' : Ω' → Bits} {α : unitInterval}

/-- For a fixed clean field whose region is covered by the boxes, the added
launches on its path are rarely fewer than half their mean. -/
theorem path_count_low (h' : MarkedClocks α P' N' B') (lam : Time) (hx : Clean x) (T : Time)
    (h : Profile ℝ) (y : ℤ) {O : Finset Observation} (hO : Proper O)
    (cov : Covered O (region d L T x h y)) :
    P' {ω | (count (region d L T x h y) (added lam O (clocksOf N' B' ω)) : ℝ) ≤
        lam * T / 2} ≤ ENNReal.ofReal (Real.exp (-((lam : ℝ) * T / 8))) := by
  have key := added_count_low h' lam hO (region_proper d L hx T h y) cov
  rwa [region_size d L hx α T h y] at key

end Upper

end TetrominoDeposition.Sh.Upright.Gain
