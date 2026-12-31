/-
Le Chen. The edge, module 11: locality on the sticky clock. Every site
that a route visits is itself the start of a route, by staying there; so a route stays within
the two outward reaches of its output, which are Poisson with mean α r. A passage reads only
the rows within three sites of that interval. This takes the place of the depth of the search,
which counts all rings.
-/
module

public import TetrominoDeposition.Mix.Edge.Sizes
public import TetrominoDeposition.Cell.Edge.RowCut
public import TetrominoDeposition.Cell.Edge.MomentTools
public import TetrominoDeposition.Cell.SquareBlocksExit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix.Edge

open Graphical Cell Chord Cell.Edge

section Routes

variable {n n' n₁ n₂ : Counts} {b : Bits} {m₁ m₂ : Marks} {s t : Time} {I : Set ℤ}

/-- Staying at y over an open window. -/
lemma stay_open (hn : good n) (b : Bits) (s u : Time) (y : ℤ) :
    ∃ (cs : List ℤ) (q : ℤ), Route n (marks b) s y (Ioo s u) cs y q := by
  rcases le_or_gt u s with h | h
  · exact ⟨[], 0, .stop fun v hv => absurd (hv.1.trans hv.2) (not_lt.mpr h)⟩
  obtain ⟨v, hvu, hq⟩ := SquareBlocksProof.quiet_before (b := b) hn.1 y (pos_of_gt h)
  obtain ⟨cs, q, hr, -⟩ := self_route (flow_answer reads_raise hn (marks b) s 0 (max s v) y)
  have hm : max s v < u := max_lt h hvu
  refine ⟨cs, q, ?_⟩
  generalize hx : y = x at hr
  cases hr with
  | stop no =>
    subst hx
    refine .stop fun t ht hc => ?_
    rcases le_or_gt t (max s v) with h1 | h1
    · exact no t ⟨ht.1, h1⟩ hc
    · exact hq t ⟨(le_max_right _ _).trans_lt h1, ht.2⟩ hc
  | step hu fire hit last read tail =>
    subst hx
    refine .step ⟨hu.1, hu.2.trans_lt hm⟩ fire hit (fun t ht hc => ?_) read tail
    rcases le_or_gt t (max s v) with h1 | h1
    · exact last t ⟨ht.1, h1⟩ hc
    · exact absurd hc (hq t ⟨(le_max_right _ _).trans_lt h1, ht.2⟩)

/-- Two catalogues that agree with a third one near I have the same routes into an output all
of whose routes, in the third one, start in I. -/
lemma route_agree (hn : good n)
    (h₁ : ∀ i ∈ I, ∀ z : ℤ, |z - i| ≤ 3 → n₁ z = n z ∧ ∀ j : ℕ, m₁ (z, j) = marks b (z, j))
    (h₂ : ∀ i ∈ I, ∀ z : ℤ, |z - i| ≤ 3 → n z = n₂ z ∧ ∀ j : ℕ, marks b (z, j) = m₂ (z, j)) :
    ∀ {y : ℤ} {w : Set Time} {cs : List ℤ} {x q : ℤ}, Route n₁ m₁ s y w cs x q → y ∈ I →
      (∀ cs' x' q', Route n (marks b) s y w cs' x' q' → x' ∈ I) →
      Route n₂ m₂ s y w cs x q := by
  intro y w cs x q hr
  induction hr with
  | @stop y w none =>
    intro hy _
    exact .stop fun u hu hc =>
      none u hu ((cover_congr (h₁ y hy) u).mpr ((cover_congr (h₂ y hy) u).mpr hc))
  | @step y w u a g c rest x z hu fire hit last read tail ih =>
    intro hy H
    have hj := Finset.mem_Icc.mp (footprint_range g _ hit)
    have ha : |a - y| ≤ 3 := by rw [abs_le]; constructor <;> omega
    obtain ⟨a1, a2⟩ := h₁ y hy a ha
    obtain ⟨a3, a4⟩ := h₂ y hy a ha
    have fire' : fires n (marks b) a u g := (fires_congr a1 a2 u g).mp fire
    have last' : ∀ v ∈ w, cover n (marks b) y v → v ≤ u := fun v hv hc =>
      last v hv ((cover_congr (h₁ y hy) v).mpr hc)
    have H' : ∀ cs' x' q', Route n (marks b) s (a + c) (Ioo s u) cs' x' q' → x' ∈ I :=
      fun cs' x' q' h => H _ _ _ (.step hu fire' hit last' read h)
    obtain ⟨cs', q', hs⟩ := stay_open hn b s u (a + c)
    exact .step hu ((fires_congr a3 a4 u g).mp fire') hit
      (fun v hv hc => last' v hv ((cover_congr (h₂ y hy) v).mpr hc)) read
      (ih (H' _ _ _ hs) H')

/-- A passage into a reads only the rows within k + 3 of a when both reaches are at most k. -/
theorem passage_reach (hn : good n) (hst : s ≤ t) {m : Marks} {a : ℤ} {k : ℕ}
    (hrow : ∀ z : ℤ, |z - a| ≤ k + 3 → n z = n' z ∧ ∀ i : ℕ, marks b (z, i) = m (z, i))
    (hL : outward false n b s t a ≤ k) (hR : outward true n b s t a ≤ k) (x : ℤ) :
    passage n (marks b) s t x a = passage n' m s t x a := by
  set I : Set ℤ := {z | |z - a| ≤ k}
  have ha : a ∈ I := by simp [I]
  have H : ∀ cs x q, Route n (marks b) s a (Ioc s t) cs x q → x ∈ I := by
    intro cs x q h
    obtain ⟨h1, h2⟩ := (reach_interval hn hst).mp (canReach.of_route h)
    show |x - a| ≤ k
    rw [abs_le]; constructor <;> omega
  have hnear : ∀ i ∈ I, ∀ z : ℤ, |z - i| ≤ 3 →
      n z = n' z ∧ ∀ j : ℕ, marks b (z, j) = m (z, j) := by
    intro i hi z hz
    refine hrow z ?_
    have hi' : |i - a| ≤ k := hi
    have := abs_sub_le z i a
    linarith
  have hw : weightsAt n (marks b) s t x a = weightsAt n' m s t x a := by
    ext q
    exact ⟨fun ⟨cs, h⟩ => ⟨cs, route_agree hn (fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩) hnear h ha H⟩,
      fun ⟨cs, h⟩ => ⟨cs, route_agree hn
        (fun i hi z hz => ⟨(hnear i hi z hz).1.symm, fun j => ((hnear i hi z hz).2 j).symm⟩)
        (fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩) h ha H⟩⟩
  unfold passage
  rw [hw]

end Routes

/-! ### The truncated profile -/

/-- On a ready film whose reaches into a are at most k, the profile at a is the profile of the
film cut to the rows near a. -/
theorem prof_eq_cut {f : Film} {r : Time} {a : ℤ} {k : ℕ} (hf : readyFilm f)
    (hL : outward false (frames f) (flags f) 0 r a ≤ k)
    (hR : outward true (frames f) (flags f) 0 r a ≤ k) : prof r a f = tprof r a k f := by
  classical
  have hg : readyFilm (cutRows (ballRows a k) f) := ready_cut hf
  have hin : ∀ z : ℤ, |z - a| ≤ k + 3 → z ∈ ballRows a k := fun z hz => by
    show |z - a| ≤ 4 * k + 4
    have : (0:ℤ) ≤ k := by positivity
    linarith
  have hp : ∀ x q : ℤ, probe (initialWindow r) x a q (tape (early r f)) ↔
      probe (initialWindow r) x a q (tape (early r (cutRows (ballRows a k) f))) := by
    intro x q
    rw [probe_early_iff hf, probe_early_iff hg, flags_marks f,
      passage_reach (m := (cutRows (ballRows a k) f).val.2) hf.1 (zero_le (a := r))
        (fun z hz => ⟨(cut_frames_in f (hin z hz)).symm, fun i => by
          rw [← flags_marks f]; exact (cut_cell_in f (hin z hz) i).symm⟩) hL hR x]
  unfold tprof prof pathTop
  simp only [fun x q => if_congr (hp x q) (rfl : (q : ℝ) = q) (rfl : (0 : ℝ) = 0)]

/-- The films with a reach into a beyond k. -/
def farSet (r : Time) (a : ℤ) (k : ℕ) : Set Film :=
  {f | k < outward false (frames f) (flags f) 0 r a ∨ k < outward true (frames f) (flags f) 0 r a}

lemma prof_near {f : Film} {r : Time} {a : ℤ} {k : ℕ} (hf : readyFilm f)
    (h : f ∉ farSet r a k) : prof r a f = tprof r a k f := by
  simp only [farSet, mem_ofPred_eq, not_or, not_lt] at h
  exact prof_eq_cut hf h.1 h.2

/-- A reach beyond 200 times its mean α r has mass at most 1/(200 α r). -/
lemma far_prob {α : unitInterval} {P : Measure Film} [IsProbabilityMeasure P]
    (hc : MarkedClocks α P frames flags) {r : Time} (h1 : 1 ≤ (α:ℝ) * r) (a : ℤ) {k : ℕ}
    (hk : 200 * ((α:ℝ) * r) ≤ k + 1) :
    P.real (toMeasurable P (farSet r a k)) ≤ 1 / (200 * ((α:ℝ) * r)) := by
  rw [measureReal_def, measure_toMeasurable, ← measureReal_def]
  set l : ℝ := (α:ℝ) * r
  have hl : 0 < l := by linarith
  have hsub : farSet r a k ⊆ reachBad 0 r {a} (l + 199 * l) := by
    intro f hf
    simp only [reachBad, Finset.mem_singleton, iUnion_iUnion_eq_left, zero_add]
    rcases hf with h | h
    · right
      have h' : ((k:ℝ) + 1) ≤ outward false (frames f) (flags f) 0 r a := by exact_mod_cast h
      show l + 199 * l ≤ _
      linarith
    · left
      have h' : ((k:ℝ) + 1) ≤ outward true (frames f) (flags f) 0 r a := by exact_mod_cast h
      show l + 199 * l ≤ _
      linarith
  refine (measureReal_mono hsub).trans ((reachBad_le hc 0 r {a} h1 (199 * l)).trans ?_)
  simp only [Finset.card_singleton, Nat.cast_one, mul_one]
  set y : ℝ := 199 * l / √l
  have hs : 0 < √l := Real.sqrt_pos.mpr hl
  have hy : 0 < y := by positivity
  have hy2 : y ^ 2 = 39601 * l := by
    simp only [y]
    rw [div_pow, Real.sq_sqrt hl.le]; field_simp; norm_num
  have he : Real.exp (-(199 * l) / √l) ≤ 2 / y ^ 2 := by
    rw [neg_div, Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have := Real.quadratic_le_exp_of_nonneg hy.le
    show 1 * y ^ 2 ≤ 2 * Real.exp y
    linarith
  have h3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  calc 2 * (Real.exp 1 * Real.exp (-(199 * l) / √l)) ≤ 2 * (3 * (2 / y ^ 2)) := by gcongr
    _ = 12 / (39601 * l) := by rw [hy2]; ring
    _ ≤ 1 / (200 * l) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

end TetrominoDeposition.Mix.Edge
