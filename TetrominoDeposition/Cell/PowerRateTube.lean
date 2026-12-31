/-
Le Chen. The region of the old path: both colours at the site of the path on each interval
between old launches. The marked launches of a timed word that fall in this region are counted
by `extras`. Book, Chapter 15 ("given an old witnessing path, stay on it at all new
launches").
-/
module

public import TetrominoDeposition.Cell.PowerRateMerge
public import TetrominoDeposition.Cell.PatternMass

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Cell.Competition

open Graphical

/-- Both colours at a site on a time interval. -/
def cols (y : ℤ) (v u : Time) : List Observation := [((y, true), v, u), ((y, false), v, u)]

/-- The region of the path of a timed word (latest first) into y, below the
time u. -/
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

/-- Two boxes at the same tag are disjoint in time. -/
def Apart (o o' : Observation) : Prop :=
  o.1 = o'.1 → Disjoint (Ioc o.2.1 o.2.2) (Ioc o'.2.1 o'.2.2)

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

/-! ### Marked timed words -/

/-- A marked launch of the timed word falls in the box. -/
def hit (o : Observation) (r : (Letter × Time) × Bool) : Bool :=
  decide (r.2 = true ∧ o.1 = r.1.1 ∧ o.2.1 < r.1.2 ∧ r.1.2 ≤ o.2.2)

/-- The marked word of a marked timed word. -/
def mk (R : List ((Letter × Time) × Bool)) : List (Letter × Bool) := R.map fun r => (r.1.1, r.2)

/-- The unmarked timed word. -/
def old (R : List ((Letter × Time) × Bool)) : List (Letter × Time) :=
  (R.filter fun r => !r.2).map Prod.fst

lemma mk_kept (R : List ((Letter × Time) × Bool)) : keptOf (mk R) = (old R).map Prod.fst := by
  simp only [keptOf, mk, old, List.filter_map, List.map_map]
  rfl

lemma mem_old {R : List ((Letter × Time) × Bool)} {q : Letter × Time} :
    q ∈ old R ↔ (q, false) ∈ R := by
  simp only [old, List.mem_map, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨⟨q', m⟩, ⟨hr, hm⟩, rfl⟩
    cases hm
    exact hr
  · intro hq
    exact ⟨(q, false), ⟨hq, rfl⟩, rfl⟩

lemma old_desc {R : List ((Letter × Time) × Bool)} (hR : R.Pairwise fun a b => b.1.2 < a.1.2) :
    (old R).Pairwise fun a b => b.2 < a.2 :=
  List.Pairwise.map _ (fun _ _ g => g) (hR.sublist List.filter_sublist)

lemma sum_ite {β : Type*} (l : List β) (p : β → Bool) :
    (l.map fun o => if p o then 1 else 0).sum = l.countP p := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]; omega

lemma cols_hit (y : ℤ) (w u v : Time) (p : Tag) :
    (cols y w u).countP (fun o => hit o ((p, v), true)) ≤ if p.1 = y then 1 else 0 := by
  obtain ⟨i, e⟩ := p
  by_cases hi : i = y
  · subst hi
    cases e <;> simp [cols, hit, List.countP_cons] <;> split_ifs <;> simp
  · have h1 : ¬ y = i := fun g => hi g.symm
    simp [cols, hit, hi, h1]

/-- A time later than the whole word is in at most one box, at the top site. -/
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
  | nil => simp [old, tubeL, cols, mk, extras]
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

end TetrominoDeposition.Cell.Competition
