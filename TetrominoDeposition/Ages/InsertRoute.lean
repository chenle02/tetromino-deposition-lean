/-
Le Chen. An extra launch never lowers the best route weight: each route of the original counts
lifts to a route of the counts with one extra ring, with the same ends and at least the same
weight. At the extra point the route stays, which pays one. Book, Chapter 14 ("an extra point
permits a stay with nonnegative gain"). Part of the proof of KernelSupply.
-/
module

public import TetrominoDeposition.Ages.InsertRing

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ages.Insert

open Graphical Cell

variable {n : Counts} {z : ℤ} {u : Time}

lemma zero_reader (e : Bool) : (0:ℤ) ∈ readers (cell e) := by
  rw [(cell_data e).2.1]
  cases e <;> simp

lemma stay_weight (e : Bool) (x : ℤ) : weight (cell e) (x - x) 0 = 1 := by
  rw [sub_self, (cell_data e).2.2 0 (zero_reader e)]
  rfl

lemma stay_hit (e : Bool) (x : ℤ) : x - x ∈ footprint (cell e) := by
  rw [(cell_data e).1, sub_self]
  exact Finset.mem_singleton_self 0

lemma cover_add (hn : regular n) (hu : 0 < u) (hq : ∀ a, ¬ring n a u) (e : Bool) (b : Bits)
    {a : ℤ} {v : Time} :
    cover (addRing z u n) (marks (addBit z (n z u) e b)) a v ↔ ring n a v ∨ (a = z ∧ v = u) := by
  rw [cover_iff, ring_add hn hu hq]

lemma fires_old (hn : regular n) (hu : 0 < u) (hq : ∀ a, ¬ring n a u) (e : Bool) (b : Bits)
    {a : ℤ} {v : Time} (hr : ring n a v) :
    fires (addRing z u n) (marks (addBit z (n z u) e b)) a v (marks b (a, leftLim (n a) v)) :=
  ⟨(ring_add hn hu hq).mpr (Or.inl hr), by
    show cell _ = cell _
    rw [bit_ring hn hq e b hr]⟩

lemma fires_new (hn : regular n) (hu : 0 < u) (hq : ∀ a, ¬ring n a u) (e : Bool) (b : Bits) :
    fires (addRing z u n) (marks (addBit z (n z u) e b)) z u (cell e) :=
  ⟨(ring_add hn hu hq).mpr (Or.inr ⟨rfl, rfl⟩), by
    show cell _ = cell e
    rw [bit_at hn hu hq]⟩

/-- The lift, on any smaller window that keeps every original ring of the
current site. Windows open at s and are closed downwards to s. -/
theorem route_lift (hn : regular n) (hu : 0 < u) (hq : ∀ a, ¬ring n a u) (e : Bool) (b : Bits)
    {s : Time} {x y q : ℤ} {w : Set Time} {cs : List ℤ}
    (h : Route n (marks b) s x w cs y q) :
    ∀ w' : Set Time, w' ⊆ w → (∀ v ∈ w, ring n x v → v ∈ w') → w ⊆ Ioi s →
      (∀ v ∈ w, Ioo s v ⊆ w) →
      ∃ cs' q', q ≤ q' ∧
        Route (addRing z u n) (marks (addBit z (n z u) e b)) s x w' cs' y q' := by
  induction h with
  | @stop x w none =>
    intro w' hw' _ _ hdown
    by_cases hz : x = z ∧ u ∈ w'
    · obtain ⟨rfl, huw⟩ := hz
      have tailR : Route (addRing x u n) (marks (addBit x (n x u) e b)) s (x + 0) (Ioo s u)
          [] (x + 0) 0 := by
        refine Route.stop fun v' hv' hc => ?_
        rw [add_zero] at hc
        rcases (cover_add hn hu hq e b).mp hc with h | h
        · exact none v' (hdown u (hw' huw) hv') (cover_iff.mpr h)
        · exact (ne_of_lt hv'.2) h.2
      have key := Route.step huw (fires_new hn hu hq e b) (stay_hit e x)
        (fun v' hv' hc => by
          rcases (cover_add hn hu hq e b).mp hc with h | h
          · exact absurd (cover_iff.mpr h) (none v' (hw' hv'))
          · exact h.2.le) (zero_reader e) tailR
      rw [add_zero, add_zero] at key
      exact ⟨_, _, by rw [stay_weight]; norm_num, key⟩
    · refine ⟨[], 0, le_rfl, Route.stop fun v' hv' hc => ?_⟩
      rcases (cover_add hn hu hq e b).mp hc with h | h
      · exact none v' (hw' hv') (cover_iff.mpr h)
      · exact hz ⟨h.1, h.2 ▸ hv'⟩
  | @step x w v a g c rest y q0 hv fire hit last read tail ih =>
    intro w' hw' hring hs hdown
    obtain ⟨hr, rfl⟩ := fire
    have hxa : x = a := by
      simp only [marks, (cell_data _).1, Finset.mem_singleton, sub_eq_zero] at hit
      exact hit
    subst hxa
    obtain ⟨rest', q1, hq1, tail'⟩ := ih (Ioo s v) subset_rfl (fun v' hv' _ => hv')
      Ioo_subset_Ioi_self (fun v' hv' => Ioo_subset_Ioo_right hv'.2.le)
    have hvw' : v ∈ w' := hring v hv hr
    have hsv : s < v := hs hv
    have old_step : ∀ W : Set Time, v ∈ W →
        (∀ v' ∈ W, ring (addRing z u n) x v' → v' ≤ v) →
        Route (addRing z u n) (marks (addBit z (n z u) e b)) s x W (c :: rest') y
          (weight (marks b (x, leftLim (n x) v)) (x - x) c + q1) :=
      fun W hvW hlast => Route.step hvW (fires_old hn hu hq e b hr)
        (by simp [marks, (cell_data _).1])
        (fun v' hv' hc => hlast v' hv' (cover_iff.mp hc)) read tail'
    by_cases hz : x = z ∧ u ∈ w' ∧ v < u
    · obtain ⟨rfl, huw, hvu⟩ := hz
      have tailR : Route (addRing x u n) (marks (addBit x (n x u) e b)) s (x + 0) (Ioo s u)
          (c :: rest') y (weight (marks b (x, leftLim (n x) v)) (x - x) c + q1) := by
        rw [add_zero]
        refine old_step (Ioo s u) ⟨hsv, hvu⟩ fun v' hv' hc => ?_
        rcases (ring_add hn hu hq).mp hc with h | h
        · exact last v' (hdown u (hw' huw) hv') (cover_iff.mpr h)
        · exact absurd h.2 (ne_of_lt hv'.2)
      refine ⟨_, _, ?_, Route.step huw (fires_new hn hu hq e b) (stay_hit e x)
        (fun v' hv' hc => ?_) (zero_reader e) tailR⟩
      · rw [stay_weight]
        omega
      · rcases (cover_add hn hu hq e b).mp hc with h | h
        · exact (last v' (hw' hv') (cover_iff.mpr h)).trans hvu.le
        · exact h.2.le
    · refine ⟨_, _, ?_, old_step w' hvw' fun v' hv' hc => ?_⟩
      · omega
      · rcases (ring_add hn hu hq).mp hc with h | h
        · exact last v' (hw' hv') (cover_iff.mpr h)
        · obtain ⟨rfl, rfl⟩ := h
          exact not_lt.mp fun hlt => hz ⟨rfl, hv', hlt⟩

/-- The lift on a closed window (s,t]. -/
theorem lift_window (hn : regular n) (hu : 0 < u) (hq : ∀ a, ¬ring n a u) (e : Bool)
    (b : Bits) {s t : Time} {x y q : ℤ} {cs : List ℤ}
    (h : Route n (marks b) s x (Ioc s t) cs y q) :
    ∃ cs' q', q ≤ q' ∧
      Route (addRing z u n) (marks (addBit z (n z u) e b)) s x (Ioc s t) cs' y q' :=
  route_lift hn hu hq e b h _ subset_rfl (fun _ hv _ => hv) Ioc_subset_Ioi_self
    (fun _ hv => Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hv.2))

end TetrominoDeposition.Ages.Insert
