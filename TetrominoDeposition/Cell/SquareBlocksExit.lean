/-
Le Chen. A path that leaves an interval splits at its first exit site. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.SquareBlocksLocal
public import TetrominoDeposition.Cell.CutRoute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell.SquareBlocksProof

open Graphical Endgame

variable {n : Counts} {b : Bits} {s t : Time} {x y q : ℤ} {cs : List ℤ} {w : Set Time}

lemma route_moves (h : Route n (marks b) s y w cs x q) : ∀ c ∈ cs, |c| ≤ 1 := by
  induction h with
  | stop => simp
  | @step y w u a g c l x k hu hf hit hm hc ht ih =>
    have h1 := (fits_launch (cell_fit b) hf hit hc).2
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl <;> norm_num
    · exact ih d hd

lemma route_quiet (h : Route n (marks b) s y w cs x q)
    (hq : ∀ u ∈ w, ¬ cover n (marks b) y u) : cs = [] ∧ x = y ∧ q = 0 := by
  cases h with
  | stop => exact ⟨rfl, rfl, rfl⟩
  | step hu hf hit => exact (hq _ hu ⟨_, _, hf, hit⟩).elim

/-- Before a positive time there is a last interval without launches at y. -/
lemma quiet_before (hn : regular n) (y : ℤ) (ht : 0 < t) :
    ∃ u < t, ∀ v ∈ Ioo u t, ¬ cover n (marks b) y v := by
  have hf := (hn y).2.2.2.1 t
  have hf' : {v | v < t ∧ ring n y v}.Finite := hf.subset fun v hv => ⟨hv.1.le, hv.2⟩
  let F := insert 0 hf'.toFinset
  have hF : F.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨F.max' hF, ?_, ?_⟩
  · rw [Finset.max'_lt_iff]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ht
    · exact ((Set.Finite.mem_toFinset _).mp hv).1
  · intro v hv hc
    have h1 : v ∈ F := Finset.mem_insert_of_mem
      ((Set.Finite.mem_toFinset _).mpr ⟨hv.2, cover_iff.mp hc⟩)
    exact absurd (Finset.le_max' F v h1) (not_le.mpr hv.1)

/-- A route splits after any prefix of its moves, at a time between launches. -/
lemma route_prefix (hn : regular n) (h : Route n (marks b) 0 y w cs x q) :
    ∀ t : Time, (w = Ioc 0 t ∨ (w = Ioo 0 t ∧ 0 < t)) → ∀ a d : List ℤ, cs = a ++ d →
      ∃ (u : Time) (k k' : ℤ), u ≤ t ∧ (w = Ioo 0 t → 0 < t → u < t) ∧
        Route n (marks b) u y (w ∩ Ioi u) a (y + a.sum) k ∧
        Route n (marks b) 0 (y + a.sum) (Ioc 0 u) d x k' ∧ q = k + k' := by
  have base : ∀ {y x q : ℤ} {w : Set Time} {cs : List ℤ}, Route n (marks b) 0 y w cs x q →
      ∀ t : Time, (w = Ioc 0 t ∨ (w = Ioo 0 t ∧ 0 < t)) →
      ∃ (u : Time) (k k' : ℤ), u ≤ t ∧ (w = Ioo 0 t → 0 < t → u < t) ∧
        Route n (marks b) u y (w ∩ Ioi u) [] (y + ([] : List ℤ).sum) k ∧
        Route n (marks b) 0 (y + ([] : List ℤ).sum) (Ioc 0 u) cs x k' ∧ q = k + k' := by
    intro y x q w cs h t hw
    simp only [List.sum_nil, add_zero]
    by_cases ho : w = Ioo 0 t ∧ 0 < t
    · obtain ⟨rfl, ht⟩ := ho
      obtain ⟨u, hu, hq⟩ := quiet_before (b := b) hn y ht
      have hq' : ∀ v ∈ Ioo 0 t ∩ Ioi u, ¬ cover n (marks b) y v :=
        fun v hv => hq v ⟨hv.2, hv.1.2⟩
      obtain ⟨z, l, e, c, k, hl, he, rfl, rfl⟩ := cut_window (zero_le (a := u)) h
        (fun v hv => ⟨hv.1, hv.2.trans_lt hu⟩) (fun v hv => hv.1)
      obtain ⟨rfl, rfl, rfl⟩ := route_quiet hl hq'
      exact ⟨u, 0, c, hu.le, fun _ _ => hu, .stop hq', he, by ring⟩
    · have hc : w = Ioc 0 t := hw.resolve_right ho
      subst hc
      refine ⟨t, 0, q, le_rfl, fun e h0 => ?_, .stop fun v hv => ?_, h, by ring⟩
      · exact (ho ⟨e, h0⟩).elim
      · exact (not_lt.mpr hv.1.2 hv.2).elim
  induction h with
  | @stop y w no =>
    intro t hw a d e
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e.symm
    exact base (.stop no) t hw
  | @step y w v a₀ g c l x k hv hf hit hm hc ht ih =>
    intro t hw a d e
    cases a with
    | nil =>
      rw [List.nil_append] at e
      subst e
      exact base (.step hv hf hit hm hc ht) t hw
    | cons c' a' =>
      rw [List.cons_append] at e
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      have hv0 : 0 < v ∧ v ≤ t := by
        rcases hw with rfl | ⟨rfl, -⟩
        · exact hv
        · exact ⟨hv.1, hv.2.le⟩
      have ha : y = a₀ := sub_eq_zero.mp
        (Finset.mem_singleton.mp (fits_launch (cell_fit b) hf hit hc).1)
      subst ha
      obtain ⟨u, k₁, k₂, hu, hlt, h1, h2, rfl⟩ := ih v (.inr ⟨rfl, hv0.1⟩) a' d rfl
      have huv : u < v := hlt rfl hv0.1
      have ew : Ioo 0 v ∩ Ioi u = Ioo u v := by
        ext z
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(zero_le (a := u)).trans_lt h.1, h.2⟩, h.1⟩⟩
      rw [ew] at h1
      refine ⟨u, _, k₂, huv.le.trans hv0.2, fun _ _ => huv.trans_le hv0.2,
        ?_, by rwa [List.sum_cons, ← add_assoc], (add_assoc _ _ _).symm⟩
      rw [List.sum_cons, ← add_assoc]
      exact .step ⟨hv, huv⟩ hf hit (fun z hz => hm z hz.1) hc h1

/-- Prefix sums with moves of size at most one reach r + 1 before they exceed it. -/
lemma first_exit (r : ℕ) (cs : List ℤ) (hc : ∀ c ∈ cs, |c| ≤ 1) :
    ∀ a d : List ℤ, cs = a ++ d → (r:ℤ) < |a.sum| →
      ∃ a' d' : List ℤ, cs = a' ++ d' ∧ |a'.sum| = r + 1 := by
  intro a
  induction a using List.reverseRecOn with
  | nil =>
    intro d _ h
    simp only [List.sum_nil, abs_zero] at h
    omega
  | append_singleton a c ih =>
    intro d e h
    by_cases h1 : (r:ℤ) < |a.sum|
    · exact ih (c :: d) (by rw [e]; simp) h1
    · refine ⟨a ++ [c], d, e, ?_⟩
      have h2 := hc c (by rw [e]; simp)
      rw [List.sum_append, List.sum_singleton] at h ⊢
      have h3 := abs_add_le a.sum c
      omega

/-- A route outside the interval of radius r passes through y ± (r + 1). -/
lemma exit_split (hn : regular n) {r : ℕ} (h : Route n (marks b) 0 y (Ioc 0 t) cs x q)
    (ho : ¬ Within .path y r (cs,x,q)) :
    ∃ (u : Time) (z k k' : ℤ), u ≤ t ∧ |z - y| = r + 1 ∧
      k ∈ weightsAt n (marks b) u t z y ∧ k' ∈ weightsAt n (marks b) 0 u x z ∧ q = k + k' := by
  simp only [Within] at ho
  push Not at ho
  obtain ⟨a, d, e, h1⟩ := ho
  have h2 : (r:ℤ) < |a.sum| := by
    have : (r:ℝ) < |((a.sum : ℤ) : ℝ)| := by
      simpa only [distance, Int.cast_add, add_sub_cancel_left] using h1
    exact_mod_cast this
  obtain ⟨a', d', e', h3⟩ := first_exit r cs (route_moves h) a d e h2
  obtain ⟨u, k, k', hu, -, h4, h5, h6⟩ := route_prefix hn h t (.inl rfl) a' d' e'
  have ew : Ioc 0 t ∩ Ioi u = Ioc u t := by
    ext z
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(zero_le (a := u)).trans_lt h.1, h.2⟩, h.1⟩⟩
  rw [ew] at h4
  exact ⟨u, y + a'.sum, k, k', hu, by rwa [add_sub_cancel_left], ⟨a', h4⟩, ⟨d', h5⟩, h6⟩

end TetrominoDeposition.Cell.SquareBlocksProof
