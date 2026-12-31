/-
Le Chen. L:mix-a44, the paths. A walk is a route without its lower end: after a launch at the
time u it goes on in the part of its window before u. So it can be cut at every time and at
every site that it visits, and two walks on ordered windows can be joined. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Ring.DyadicBox.Target
public import TetrominoDeposition.Cell.RouteSize
import TetrominoDeposition.Ring.DyadicBox.Concatenate

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Ordinary

open Graphical
open Ring.Lift (visits seen seen_cons)
open Ring.Box (route_visits)

variable {n : Counts} {b : Marks} {s t : Time} {w w₁ w₂ : Set Time} {x y z q q₁ q₂ : ℤ}
  {cs cs₁ cs₂ : List ℤ}

/-- A route on the window w, read backwards, without a lower end. -/
inductive Trail (n : Counts) (b : Marks) : ℤ → Set Time → List ℤ → ℤ → ℤ → Prop
  | stop {x : ℤ} {w : Set Time} (no : ∀ u ∈ w, ¬cover n b x u) : Trail n b x w [] x 0
  | step {x : ℤ} {w : Set Time} {u : Time} {a : ℤ} {g : Mark} {c : ℤ} {rest : List ℤ} {y z : ℤ}
      (hu : u ∈ w) (fire : fires n b a u g)
      (hit : x-a ∈ footprint g) (last : ∀ v ∈ w, cover n b x v → v ≤ u)
      (read : c ∈ readers g) (tail : Trail n b (a+c) (w ∩ Iio u) rest y z) :
      Trail n b x w (c :: rest) y (weight g (x-a) c + z)

/-- A window that has all the times between s and each of its times. -/
def Full (s : Time) (w : Set Time) : Prop := ∀ u ∈ w, w ∩ Iio u = Ioo s u

lemma Full.tail (h : Full s w) {u : Time} (hu : u ∈ w) : Full s (Ioo s u) := by
  rw [← h u hu]
  intro v hv
  have hvu : v < u := hv.2
  rw [inter_assoc, Iio_inter_Iio, min_eq_right hvu.le]
  exact h v hv.1

lemma trail_iff_route (h : Full s w) : Trail n b x w cs y q ↔ Route n b s x w cs y q := by
  constructor
  · intro k
    induction k with
    | stop no => exact .stop no
    | step hu fire hit last read tail ih =>
      have e := h _ hu
      refine .step hu fire hit last read ?_
      rw [e] at ih
      exact ih (h.tail hu)
  · intro k
    induction k with
    | stop no => exact .stop no
    | step hu fire hit last read tail ih =>
      refine .step hu fire hit last read ?_
      rw [h _ hu]
      exact ih (h.tail hu)

/-- Two walks on ordered windows make one walk. -/
lemma Trail.join (h₁ : Trail n b x w₁ cs₁ z q₁) (h₂ : Trail n b z w₂ cs₂ y q₂)
    (ho : ∀ v ∈ w₂, ∀ u ∈ w₁, v < u) : Trail n b x (w₂ ∪ w₁) (cs₁ ++ cs₂) y (q₁ + q₂) := by
  induction h₁ with
  | @stop x w no =>
    rw [List.nil_append, zero_add]
    cases h₂ with
    | stop hn => exact .stop fun v hv => hv.elim (hn v) (no v)
    | @step _ _ u _ _ _ _ _ _ hu fire hit last read tail =>
      refine .step (.inl hu) fire hit (fun v hv hc => hv.elim (fun h => last v h hc)
        fun h => (no v h hc).elim) read ?_
      have e : (w₂ ∪ w) ∩ Iio u = w₂ ∩ Iio u := by
        ext v
        refine ⟨fun hv => ⟨hv.1.resolve_right fun h => ?_, hv.2⟩, fun hv => ⟨.inl hv.1, hv.2⟩⟩
        exact lt_asymm hv.2 (ho u hu v h)
      rwa [e]
  | @step x w u a g c rest z' p hu fire hit last read tail ih =>
    rw [List.cons_append, add_assoc]
    refine .step (.inr hu) fire hit (fun v hv hc => hv.elim (fun h => (ho v h u hu).le)
      fun h => last v h hc) read ?_
    have e : (w₂ ∪ w) ∩ Iio u = w₂ ∪ (w ∩ Iio u) := by
      rw [union_inter_distrib_right, inter_eq_left.2 fun v hv => ho v hv u hu]
    rw [e]
    exact ih h₂ fun v hv r hr => ho v hv r hr.1

/-- A walk is cut between any two ordered parts of its window. -/
lemma Trail.cut (h : Trail n b x w cs y q) : ∀ {w₁ w₂ : Set Time}, w = w₂ ∪ w₁ →
    (∀ v ∈ w₂, ∀ u ∈ w₁, v < u) → ∃ z cs₁ cs₂ q₁ q₂, Trail n b x w₁ cs₁ z q₁ ∧
      Trail n b z w₂ cs₂ y q₂ ∧ cs = cs₁ ++ cs₂ ∧ q = q₁ + q₂ := by
  induction h with
  | @stop x w no =>
    rintro w₁ w₂ rfl -
    exact ⟨x, [], [], 0, 0, .stop fun u hu => no u (.inr hu), .stop fun u hu => no u (.inl hu),
      rfl, rfl⟩
  | @step x w u a g c rest y p hu fire hit last read tail ih =>
    rintro w₁ w₂ rfl ho
    by_cases h₁ : u ∈ w₁
    · have e : (w₂ ∪ w₁) ∩ Iio u = w₂ ∪ (w₁ ∩ Iio u) := by
        rw [union_inter_distrib_right, inter_eq_left.2 fun v hv => ho v hv u h₁]
      obtain ⟨z, l, r, i, j, k₁, k₂, rfl, rfl⟩ := ih e fun v hv r hr => ho v hv r hr.1
      exact ⟨z, c :: l, r, _, j, .step h₁ fire hit (fun v hv => last v (.inr hv)) read k₁, k₂,
        rfl, (add_assoc _ _ _).symm⟩
    · have h₂ : u ∈ w₂ := hu.resolve_right h₁
      have e : (w₂ ∪ w₁) ∩ Iio u = w₂ ∩ Iio u := by
        ext v
        refine ⟨fun hv => ⟨hv.1.resolve_right fun h => ?_, hv.2⟩, fun hv => ⟨.inl hv.1, hv.2⟩⟩
        exact lt_asymm hv.2 (ho u h₂ v h)
      rw [e] at tail
      refine ⟨x, [], c :: rest, 0, _, .stop fun v hv hc => ?_, .step h₂ fire hit
        (fun v hv => last v (.inl hv)) read tail, rfl, (zero_add _).symm⟩
      exact (ho u h₂ v hv).not_ge (last v (.inr hv) hc)

/-- A walk is cut at each site that it visits: at its first site, or at a time of the window, where
the launch at that time belongs to the first part. -/
lemma Trail.at_site {m : Cell.Bits} (h : Trail n (Cell.marks m) x w cs y q)
    (hz : z ∈ seen x (visits x cs)) :
    ∃ w₁ w₂ : Set Time, (w₁ = ∅ ∧ w₂ = w ∨ ∃ u ∈ w, w₁ = w ∩ Ici u ∧ w₂ = w ∩ Iio u) ∧
      ∃ cs₁ cs₂ q₁ q₂, Trail n (Cell.marks m) x w₁ cs₁ z q₁ ∧
        Trail n (Cell.marks m) z w₂ cs₂ y q₂ ∧ q = q₁ + q₂ := by
  induction h with
  | @stop x w no =>
    obtain rfl : z = x := by simpa [seen, visits] using hz
    exact ⟨∅, w, .inl ⟨rfl, rfl⟩, [], [], 0, 0, .stop fun u hu => hu.elim, .stop no, rfl⟩
  | @step x w u a g c rest y p hu fire hit last read tail ih =>
    rw [visits, seen_cons, mem_insert_iff] at hz
    rcases hz with rfl | hz
    · exact ⟨∅, w, .inl ⟨rfl, rfl⟩, [], c :: rest, 0, _, .stop fun u hu => hu.elim,
        .step hu fire hit last read tail, (zero_add _).symm⟩
    · have hxa : x = a := by
        have h := hit
        rwa [← fire.2, Cell.marks, (Cell.cell_data _).1, Finset.mem_singleton, sub_eq_zero] at h
      rw [hxa] at hz
      obtain ⟨w₁, w₂, hw, cs₁, cs₂, q₁, q₂, h₁, h₂, rfl⟩ := ih hz
      rcases hw with ⟨rfl, rfl⟩ | ⟨v, hv, rfl, rfl⟩
      · refine ⟨_, _, .inr ⟨u, hu, rfl, rfl⟩, c :: cs₁, cs₂, _, q₂, .step ⟨hu, le_rfl⟩ fire hit
          (fun v hv => last v hv.1) read ?_, h₂, (add_assoc _ _ _).symm⟩
        have e : w ∩ Ici u ∩ Iio u = ∅ := by
          ext v
          simp only [mem_inter_iff, mem_Ici, mem_Iio, mem_empty_iff_false, iff_false]
          exact fun h => h.2.not_ge h.1.2
        rwa [e]
      · have hvu : v < u := hv.2
        refine ⟨_, _, .inr ⟨v, hv.1, rfl, rfl⟩, c :: cs₁, cs₂, _, q₂, .step ⟨hu, hvu.le⟩ fire
          hit (fun v hv => last v hv.1) read ?_, ?_, (add_assoc _ _ _).symm⟩
        · rwa [inter_right_comm]
        · rwa [inter_assoc, Iio_inter_Iio, min_eq_right hvu.le] at h₂

/-- The pieces of the clocks of `segment` are walks. -/
lemma segment_iff_trail {m : Cell.Bits} {V : Set ℤ} (hs : w ⊆ Ici s)
    (hw : ∀ u ∈ w, Ioo s u ⊆ w) :
    Ring.Box.segment n m s w x y q V ↔
      ∃ cs, Trail n (Cell.marks m) x w cs y q ∧ V = seen x (visits x cs) := by
  have f₁ : Full s (w ∩ Ioi s) := by
    intro u hu
    ext v
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hw u hu.1 h, h.1⟩, h.2⟩⟩
  have f₂ : Full s (w ∩ {s}) := by
    rintro u ⟨-, rfl⟩
    ext v
    refine ⟨fun h => ?_, fun h => (h.1.trans h.2).false.elim⟩
    obtain ⟨⟨-, rfl⟩, h⟩ := h
    exact (lt_irrefl _ h).elim
  have ho : ∀ v ∈ w ∩ {s}, ∀ u ∈ w ∩ Ioi s, v < u := by
    rintro v ⟨-, rfl⟩ u hu
    exact hu.2
  have e : w = (w ∩ {s}) ∪ (w ∩ Ioi s) := by
    rw [← inter_union_distrib_left, singleton_union, insert_Ioi, inter_eq_left.2 hs]
  constructor
  · rintro ⟨z, r, p, U, W, ⟨cs₁, h₁, rfl⟩, ⟨cs₂, h₂, rfl⟩, rfl, rfl⟩
    refine ⟨cs₁ ++ cs₂, ?_, ((route_visits h₁).2 cs₂).symm⟩
    have := ((trail_iff_route f₁).2 h₁).join ((trail_iff_route f₂).2 h₂) ho
    rwa [← e] at this
  · rintro ⟨cs, h, rfl⟩
    obtain ⟨z, cs₁, cs₂, q₁, q₂, h₁, h₂, rfl, rfl⟩ := h.cut e ho
    have r₁ := (trail_iff_route f₁).1 h₁
    exact ⟨z, q₁, q₂, _, _, ⟨cs₁, r₁, rfl⟩, ⟨cs₂, (trail_iff_route f₂).1 h₂, rfl⟩, rfl,
      (route_visits r₁).2 cs₂⟩

/-- At one time there is at most one launch. -/
lemma Trail.instant {m : Cell.Bits} (h : Trail n (Cell.marks m) x w cs y q) (hw : w ⊆ {t}) :
    |x - y| ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 := by
  have hf : Full t w := by
    intro u hu
    obtain rfl := hw hu
    ext v
    refine ⟨fun h => ?_, fun h => (h.1.trans h.2).false.elim⟩
    obtain rfl := hw h.1
    exact (lt_irrefl _ h.2).elim
  have hl : cs.length ≤ 1 := by
    cases h with
    | stop => simp
    | step hu _ _ _ _ tail =>
      obtain rfl := hw hu
      cases tail with
      | stop => simp
      | step hv => exact (lt_irrefl _ (hw hv.1 ▸ hv.2)).elim
  have h₁ := Cell.cell_size ((trail_iff_route hf).1 h)
  have h₂ : (cs.length : ℤ) ≤ 1 := by exact_mod_cast hl
  exact ⟨abs_sub_comm x y ▸ h₁.1.trans h₂, h₁.2.1, h₁.2.2.trans h₂⟩

end TetrominoDeposition.Mix.Ordinary
