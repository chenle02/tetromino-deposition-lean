/-
Le Chen. Proof of L:mix-redraw, second part: every segment of a path is
the difference of two paths from the latest age, after an extension by stays. Book, Chapter
19.
-/
module

public import TetrominoDeposition.Mix.PathCount

@[expose] public section
noncomputable section

open Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell

variable {n : Counts} {w : Noise} {q q' : ℝ} {a t T : Time} {e : Bool} {x y y' : ℤ}
  {c d : List ℤ}

/-- The cut t comes before the age T. If T is not read the order is strict. -/
def before (e : Bool) (t T : Time) : Prop := if e then t ≤ T else t < T

lemma before_window {u : Time} (h : u ∈ window e t T) : t < u := by
  cases e <;> exact h.1

lemma window_split (h : before e t T) (hat : a ≤ t) {v : Time} :
    v ∈ window e a T ↔ v ∈ window e t T ∨ v ∈ Ioc a t := by
  cases e
  · simp only [before, window, Bool.false_eq_true, ite_false, mem_Ioo, mem_Ioc] at *
    constructor
    · rintro ⟨h1, h2⟩
      exact (lt_or_ge t v).imp (fun h => ⟨h, h2⟩) fun h => ⟨h1, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨hat.trans_lt h1, h2⟩
      · exact ⟨h1, h2.trans_lt h⟩
  · simp only [before, window, ite_true, mem_Ioc] at *
    constructor
    · rintro ⟨h1, h2⟩
      exact (lt_or_ge t v).imp (fun h => ⟨h, h2⟩) fun h => ⟨h1, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨hat.trans_lt h1, h2⟩
      · exact ⟨h1, h2.trans h⟩

lemma NoiseRoute.cast (h : NoiseRoute 0 n w a e t x c y q) (hq : q = q') :
    NoiseRoute 0 n w a e t x c y q' := hq ▸ h

lemma top_closed (v : Time → ℝ) (t : Time) : topValue true v t = v t := rfl

lemma top_open (v : Time → ℝ) (t : Time) : topValue false v t = leftLim v t := rfl

/-- Paths join at a cut. -/
lemma NoiseRoute.join (h : NoiseRoute 0 n w t e T x d y' q') (hT : before e t T) (hat : a ≤ t)
    (h' : NoiseRoute 0 n w a true t y' c y q) :
    NoiseRoute 0 n w a e T x (d ++ c) y (q' + q) := by
  induction h with
  | @stop e T x no =>
    rw [List.nil_append]
    cases h' with
    | stop no' =>
      refine (NoiseRoute.stop fun v hv =>
        ((window_split hT hat).mp hv).elim (no v) (no' v)).cast ?_
      rw [top_closed]; ring
    | @step _ _ _ u i rest _ q hu hit last hi tail =>
      refine (NoiseRoute.step ((window_split hT hat).mpr (Or.inr hu)) hit
        (fun v hv hr => ((window_split hT hat).mp hv).elim (fun h => (no v h hr).elim)
          fun h => last v h hr) hi tail).cast ?_
      rw [top_closed]; ring
  | @step e T x u i rest _ q₀ hu hit last hi tail ih =>
    rw [List.cons_append]
    refine (NoiseRoute.step ((window_split hT hat).mpr (Or.inl hu)) hit
      (fun v hv hr => ((window_split hT hat).mp hv).elim (fun h => last v h hr)
        fun h => h.2.trans (before_window hu).le) hi
      (ih (show t < u from before_window hu) h')).cast ?_
    ring

/-- A path that starts just before a ring is continued at the ring by a stay. -/
lemma NoiseRoute.close_ring (hr : ring n x t) (hat : a < t)
    (h : NoiseRoute 0 n w a false t x c y q) : NoiseRoute 0 n w a true t x (0 :: c) y q := by
  refine (NoiseRoute.step (show t ∈ window true a t from ⟨hat, le_rfl⟩) hr
    (fun v hv _ => hv.2) (Or.inr (Or.inl rfl)) (by rwa [add_zero])).cast ?_
  rw [top_closed]; simp

/-- Without a ring at the age only the first value changes. -/
lemma NoiseRoute.close_quiet (hr : ¬ ring n x t) (h : NoiseRoute 0 n w a false t x c y q) :
    NoiseRoute 0 n w a true t x c y (q + (w x t - leftLim (w x) t)) := by
  have hw {v : Time} (hv : v ∈ window true a t) (hg : ring n x v) : v ∈ window false a t :=
    ⟨hv.1, lt_of_le_of_ne hv.2 fun h => hr (h ▸ hg)⟩
  cases h with
  | stop no =>
    refine (NoiseRoute.stop fun v hv hg => no v (hw hv hg) hg).cast ?_
    rw [top_closed, top_open]; ring
  | step hu hit last hi tail =>
    refine (NoiseRoute.step (e := true) (Ioo_subset_Ioc_self hu) hit
      (fun v hv hg => last v (hw hv hg) hg) hi tail).cast ?_
    rw [top_closed, top_open]; ring

/-- The path that always stays. -/
lemma stay_path (hn : regular n) (w : Noise) (a : Time) (x : ℤ) : ∀ (e : Bool) (T : Time),
    ∃ m q, NoiseRoute 0 n w a e T x (List.replicate m 0) x q := by
  suffices H : ∀ (k : ℕ) (e : Bool) (T : Time), {u | u ∈ window e a T ∧ ring n x u}.ncard = k →
      ∃ m q, NoiseRoute 0 n w a e T x (List.replicate m 0) x q from fun e T => H _ e T rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro e T hk
    rcases last_or_none (w := window e a T) (t := T) hn (marks allSticky) x
      (fun _ h => (window_sub h).2) with no | ⟨u, i, g, l⟩
    · exact ⟨0, _, .stop fun v hv hr => no v hv (cover_iff.mpr hr)⟩
    · have hr := cover_iff.mp l.covers
      have hlt : {v | v ∈ window false a u ∧ ring n x v}.ncard < k := by
        rw [← hk]
        refine ncard_lt_ncard ⟨fun v hv => ⟨?_, hv.2⟩, fun h => ?_⟩
          (((hn x).2.2.2.1 T).subset fun v hv => ⟨(window_sub hv.1).2, hv.2⟩)
        · have h1 : v < u := hv.1.2
          have h2 := l.mem
          cases e
          · exact ⟨hv.1.1, h1.trans h2.2⟩
          · exact ⟨hv.1.1, h1.le.trans h2.2⟩
        · exact lt_irrefl u (h (show u ∈ _ from ⟨l.mem, hr⟩)).1.2
      obtain ⟨m, q, h⟩ := ih _ hlt false u rfl
      exact ⟨m+1, _, .step (c := 0) l.mem hr (fun v hv hg => l.maximal v hv (cover_iff.mpr hg))
        (Or.inr (Or.inl rfl)) (by simpa using h)⟩

lemma NoiseRoute.reach {r : ℝ} (h : NoiseRoute r n w a e t x c y q) :
    |(y : ℝ) - x| ≤ c.length := by
  induction h with
  | stop _ => simp
  | @step _ _ x u i rest y _ _ _ _ hi _ ih =>
    have h1 : |(i : ℝ)| ≤ 1 := by rcases hi with rfl | rfl | rfl <;> simp
    rw [List.length_cons, Nat.cast_succ]
    calc |(y : ℝ) - x| = |((y : ℝ) - (x + i : ℤ)) + i| := by push_cast; ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add ih h1)

/-- If all paths from the age B are short and quiet down to every cut in [A,B], and the noise
at x itself is quiet on the longer interval [A',B], then every segment is short and quiet. -/
theorem segment_bound (hn : regular n) (hw : IsCadlag (w x)) {A' A B : Time} {J : ℕ} {b : ℝ}
    (hA : A' ≤ A) (hA' : A' = A → A = 0)
    (G : ∀ v ∈ Icc A B, ∀ d y q, NoiseRoute 0 n w v true B x d y q → d.length ≤ J ∧ |q| ≤ b)
    (G' : ∀ v ∈ Icc A' B, |w x B - w x v| ≤ b)
    (ht : t ∈ Icc A B) (ha : a ∈ Icc A t) (h : NoiseRoute 0 n w a e t x c y q) :
    c.length ≤ J ∧ |q| ≤ 2 * b := by
  obtain ⟨m, q₀, hs⟩ := stay_path hn w t x true B
  have hsb := (G t ht _ _ _ hs).2
  have haB : a ∈ Icc A B := ⟨ha.1, ha.2.trans ht.2⟩
  have hb : 0 ≤ b := (abs_nonneg _).trans hsb
  -- a closed segment
  have closed : ∀ {c' : List ℤ} {q' : ℝ}, NoiseRoute 0 n w a true t x c' y q' →
      m + c'.length ≤ J ∧ |q₀ + q'| ≤ b := by
    intro c' q' h'
    have := G a haB _ _ _ (hs.join (show t ≤ B from ht.2) ha.2 h')
    simpa using this
  have hdiff : ∀ {p s : ℝ}, |p| ≤ b → |s| ≤ b → |p - s| ≤ 2 * b := fun hp hs =>
    (abs_sub _ _).trans (by linarith)
  have left : ∃ l, Tendsto (w x) (𝓝[<] t) (𝓝 l) := hw.tendsto_nhdsLT t
  cases e with
  | true =>
    obtain ⟨h1, h2⟩ := closed h
    exact ⟨by omega, by simpa using hdiff h2 hsb⟩
  | false =>
    by_cases hbot : 𝓝[<] t = ⊥
    · -- the age zero
      have hl : leftLim (w x) t = w x t := leftLim_eq_of_eq_bot _ hbot
      have ht0 : t = 0 := by
        by_contra h0
        exact (nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.mpr h0⟩).ne hbot
      have hat : a = t := le_antisymm ha.2 (ht0 ▸ zero_le)
      subst hat
      cases h with
      | stop _ => simpa [topValue, hl] using hb
      | step hu => exact (lt_irrefl _ (hu.1.trans hu.2)).elim
    have : (𝓝[<] t).NeBot := ⟨hbot⟩
    have hl : Tendsto (w x) (𝓝[<] t) (𝓝 (leftLim (w x) t)) := by
      obtain ⟨l, hl⟩ := left
      rwa [leftLim_eq_of_tendsto hl]
    have ht0 : 0 < t := by
      by_contra h0
      have : t = 0 := le_antisymm (not_lt.mp h0) zero_le
      subst this
      exact hbot (by simp)
    rcases ha.2.eq_or_lt with rfl | hat
    · -- an empty segment: the jump at one age
      cases h with
      | step hu => exact (lt_irrefl _ (hu.1.trans hu.2)).elim
      | stop _ =>
        refine ⟨by simp, ?_⟩
        have hlt : A' < a := by
          rcases hA.eq_or_lt with h | h
          · exact (h.trans (hA' h)).trans_lt ht0
          · exact h.trans_le ht.1
        have hlim : Tendsto (fun v => (w x B - w x a) - (w x B - w x v)) (𝓝[<] a)
            (𝓝 (leftLim (w x) a - w x a)) := by
          have := (tendsto_const_nhds (x := w x a)).neg.add hl
          refine (this.congr fun v => by ring).trans_eq (by ring_nf)
        simp only [topValue, Bool.false_eq_true, ite_false]
        refine le_of_tendsto hlim.abs ?_
        filter_upwards [Ioo_mem_nhdsLT hlt] with v hv
        exact hdiff (G' _ ⟨hA.trans ht.1, ht.2⟩) (G' _ ⟨hv.1.le, hv.2.le.trans ht.2⟩)
    · by_cases hr : ring n x t
      · obtain ⟨h1, h2⟩ := closed (h.close_ring hr hat)
        rw [List.length_cons] at h1
        exact ⟨by omega, by simpa using hdiff h2 hsb⟩
      · obtain ⟨h1, h2⟩ := closed (h.close_quiet hr)
        refine ⟨by omega, ?_⟩
        have hlim : Tendsto (fun v => (q₀ + (q + (w x t - leftLim (w x) t))) -
            (q₀ + (w x t - w x v))) (𝓝[<] t) (𝓝 q) := by
          have := (tendsto_const_nhds (x := q - leftLim (w x) t)).add hl
          refine (this.congr fun v => by ring).trans_eq (by ring_nf)
        -- no ring just before t
        have hq : ∀ᶠ v in 𝓝[<] t, ∀ u ∈ Ioc v t, ¬ ring n x u := by
          have hf := (hn x).2.2.2.1 t
          have : ∀ᶠ v in 𝓝[<] t, ∀ u ∈ {u | u ≤ t ∧ ring n x u}, u ≤ v := by
            rw [eventually_all_finite hf]
            intro u hu
            filter_upwards [Ioo_mem_nhdsLT (lt_of_le_of_ne hu.1 fun h => hr (h ▸ hu.2))] with v hv
            exact hv.1.le
          filter_upwards [this] with v hv u hu hg
          exact absurd (hv u ⟨hu.2, hg⟩) (not_le.mpr hu.1)
        refine le_of_tendsto hlim.abs ?_
        filter_upwards [hq, Ioo_mem_nhdsLT hat] with v hv hva
        refine hdiff h2 ?_
        have hstop : NoiseRoute 0 n w v true t x [] x (w x t - w x v) := by
          simpa [topValue] using NoiseRoute.stop (r := 0) (e := true) hv
        exact (G v ⟨ha.1.trans hva.1.le, hva.2.le.trans ht.2⟩ _ _ _
          (hs.join (show t ≤ B from ht.2) hva.2.le hstop)).2

end TetrominoDeposition.Mix
