/-
Le Chen. The edge chord, module 10: locality of passages. A passage into a reads only the rows
near the routes into a; when no chain of k + 1 steps leaves a, every route stays within 4k of
a and reads only rows within 4k + 3 of a. Used for the separated variance (Book, Chapter 14:
"stop each search on leaving the box ... The truncated scores are independent"). (departure A
≥ A₀).
-/
module

public import TetrominoDeposition.Cell.Edge.PairedOrder

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical Chord

section Rows

variable {n n' : Counts} {b b' : Marks} {s : Time}

lemma ring_congr {z : ℤ} (h : n z = n' z) (u : Time) : ring n z u ↔ ring n' z u := by
  unfold ring; rw [h]

lemma fires_congr {z : ℤ} (h : n z = n' z) (hb : ∀ i : ℕ, b (z, i) = b' (z, i)) (u : Time)
    (g : Mark) : fires n b z u g ↔ fires n' b' z u g := by
  unfold fires
  rw [ring_congr h u, h, hb]

lemma cover_congr {y : ℤ}
    (hrow : ∀ z : ℤ, |z - y| ≤ 3 → n z = n' z ∧ ∀ i : ℕ, b (z, i) = b' (z, i)) (u : Time) :
    cover n b y u ↔ cover n' b' y u := by
  unfold cover
  refine exists_congr fun a => exists_congr fun g => ?_
  constructor
  · rintro ⟨hf, hj⟩
    have hr := Finset.mem_Icc.mp (footprint_range g _ hj)
    obtain ⟨h1, h2⟩ := hrow a (by rw [abs_le]; constructor <;> omega)
    exact ⟨(fires_congr h1 h2 u g).mp hf, hj⟩
  · rintro ⟨hf, hj⟩
    have hr := Finset.mem_Icc.mp (footprint_range g _ hj)
    obtain ⟨h1, h2⟩ := hrow a (by rw [abs_le]; constructor <;> omega)
    exact ⟨(fires_congr h1 h2 u g).mpr hf, hj⟩

/-- A chain of m steps reads only the rows within 4m of its start. -/
lemma chain_transfer : ∀ (m : ℕ) (y : ℤ) (w : Set Time),
    (∀ z : ℤ, |z - y| ≤ 4 * m → n z = n' z) → chain n' s m y w → chain n s m y w
  | 0, _, _, _, _ => trivial
  | m + 1, y, w, hrow, ⟨u, hu, j, hj, hring, c, hc, hch⟩ => by
    have hj' := Finset.mem_Icc.mp hj
    have hc' := Finset.mem_Icc.mp hc
    refine ⟨u, hu, j, hj, ?_, c, hc, ?_⟩
    · refine (ring_congr (hrow (y - j) ?_) u).mpr hring
      rw [abs_le]; push_cast; constructor <;> omega
    · refine chain_transfer m (y - j + c) (Set.Ioo s u) (fun z hz => hrow z ?_) hch
      rw [abs_le] at hz ⊢; push_cast at hz ⊢; constructor <;> omega

/-- A route into y, with no chain of j + 1 steps from y, is also a route of any catalogue that
agrees with it on the rows within 4j + 4 of y. -/
lemma route_move : ∀ {y : ℤ} {w : Set Time} {cs : List ℤ} {x q : ℤ},
    Route n b s y w cs x q → ∀ j : ℕ, ¬ chain n s (j + 1) y w →
      (∀ z : ℤ, |z - y| ≤ 4 * j + 4 → n z = n' z ∧ ∀ i : ℕ, b (z, i) = b' (z, i)) →
      Route n' b' s y w cs x q := by
  intro y w cs x q hr
  induction hr with
  | @stop y w none =>
    intro j _ hrow
    refine Route.stop fun u hu hc => none u hu ?_
    refine (cover_congr (fun z hz => hrow z ?_) u).mpr hc
    have : (0 : ℤ) ≤ 4 * j := by positivity
    linarith
  | @step y w u a g c rest x z hu fire hit last read tail ih =>
    intro j hd hrow
    have hj' := Finset.mem_Icc.mp (footprint_range g _ hit)
    have hc' := Finset.mem_Icc.mp (readers_range read)
    have hring : ring n (y - (y - a)) u := by rw [show y - (y - a) = a by ring]; exact fire.1
    have hrow3 : ∀ z : ℤ, |z - y| ≤ 3 → n z = n' z ∧ ∀ i : ℕ, b (z, i) = b' (z, i) := by
      intro z hz
      refine hrow z ?_
      have : (0 : ℤ) ≤ 4 * j := by positivity
      linarith
    obtain ⟨ha1, ha2⟩ := hrow3 a (by rw [abs_le]; constructor <;> omega)
    cases j with
    | zero =>
      exact absurd ⟨u, hu, y - a, footprint_range g _ hit, hring, c, readers_range read,
        trivial⟩ hd
    | succ j =>
      have hd' : ¬ chain n s (j + 1) (a + c) (Set.Ioo s u) := by
        intro hch
        refine hd ⟨u, hu, y - a, footprint_range g _ hit, hring, c, readers_range read, ?_⟩
        rwa [show y - (y - a) + c = a + c by ring]
      have hrow' : ∀ z : ℤ, |z - (a + c)| ≤ 4 * j + 4 →
          n z = n' z ∧ ∀ i : ℕ, b (z, i) = b' (z, i) := by
        intro z hz
        refine hrow z ?_
        rw [abs_le] at hz ⊢; push_cast at hz ⊢; constructor <;> omega
      exact Route.step hu ((fires_congr ha1 ha2 u g).mp fire) hit
        (fun v hv hcv => last v hv ((cover_congr hrow3 v).mpr hcv)) read
        (ih j hd' hrow')

end Rows

/-- Locality. If no chain of k + 1 steps leaves the output a during (s, t] (Graphical `chain`,
the envelope of every route), then the routes into a, and hence every passage into a, are the
same for two catalogues that agree on the whole rows within distance 4k + 4 of a. A route step
moves the current site by at most 4 (footprint ⊆ [0,3], readers ⊆ [−1,4]) and reads only the
rows within 3 of the current site. -/
theorem passage_local {n n' : Counts} {b b' : Marks} {s t : Time} {a : ℤ} {k : ℕ}
    (hn : good n) (hn' : good n')
    (hrow : ∀ z : ℤ, |z - a| ≤ 4 * k + 4 → n z = n' z ∧ ∀ i : ℕ, b (z, i) = b' (z, i))
    (hd : ¬ chain n s (k + 1) a (Set.Ioc s t)) (x : ℤ) :
    passage n b s t x a = passage n' b' s t x a := by
  -- The statement carries `good n` and `good n'`; the proof does not need them.
  have _ : good n ∧ good n' := ⟨hn, hn'⟩
  have hrow' : ∀ z : ℤ, |z - a| ≤ 4 * k + 4 → n' z = n z ∧ ∀ i : ℕ, b' (z, i) = b (z, i) :=
    fun z hz => ⟨(hrow z hz).1.symm, fun i => ((hrow z hz).2 i).symm⟩
  have hd' : ¬ chain n' s (k + 1) a (Set.Ioc s t) := fun h =>
    hd (chain_transfer (k + 1) a _ (fun z hz => (hrow z (by push_cast at hz; linarith)).1) h)
  have hw : weightsAt n b s t x a = weightsAt n' b' s t x a := by
    ext q
    exact ⟨fun ⟨cs, h⟩ => ⟨cs, route_move h k hd hrow⟩,
      fun ⟨cs, h⟩ => ⟨cs, route_move h k hd' hrow'⟩⟩
  unfold passage
  rw [hw]

/-- The film form: the flat score into a over (0, r] is the same on two films that agree on
the rows within 4k + 4 of a, when the first has no chain of k + 1 steps from a. Both films are
ready (a.e. true), since the profile is read through the flow, not through routes. -/
theorem prof_local {f g : Film} {r : Time} {a : ℤ} {k : ℕ}
    (hf : readyFilm f) (hg : readyFilm g)
    (hrow : ∀ z : ℤ, |z - a| ≤ 4 * k + 4 →
      frames f z = frames g z ∧ ∀ i : ℕ, f.val.2 (z, i) = g.val.2 (z, i))
    (hd : ¬ chain (frames f) 0 (k + 1) a (Set.Ioc 0 r)) :
    prof r a f = prof r a g := by
  classical
  have hp : ∀ x q : ℤ, probe (initialWindow r) x a q (tape (early r f)) ↔
      probe (initialWindow r) x a q (tape (early r g)) := by
    intro x q
    rw [probe_early_iff hf, probe_early_iff hg,
      passage_local hf.1 hg.1 hrow hd x]
  unfold prof pathTop
  simp only [fun x q => if_congr (hp x q) (rfl : (q : ℝ) = q) (rfl : (0 : ℝ) = 0)]

end TetrominoDeposition.Cell.Edge
