/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.LegBound
public import TetrominoDeposition.Graphical.Arrivals

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {s t r a : Time} {v w : Window} {side : EndFixed}
  {x y z i j q k : ℤ} {u p : ℝ}

lemma anchor_hit : ∀ g : Mark, 0 ∈ footprint g := by decide

lemma anchor_arrival (hn : regular n) (b : Marks) {j : ℕ} (hj : j < n z t) :
    cover n b z (arrival n z t j) := by
  exact ⟨z,_,⟨(arrival_spec hn hj).1,rfl⟩,by simpa using anchor_hit _⟩

lemma arrival_order (hn : regular n) {j k : ℕ} (h : j < k) (hk : k < n z t) :
    arrival n z t j < arrival n z t k := by
  obtain ⟨hr,he⟩ := arrival_spec hn (h.trans hk)
  apply before_arrival hn hk
  rw [((hn z).2.2.2.2 _ hr).1,he]
  exact h

/-- The stay predecessor is available at every covering launch.
Every launch anchored here is one such cover and contributes at least one. -/
lemma anchor_count_route (hn : regular n) {w : Set Time} {v m : ℕ}
    (h : Answer raise n b 0 0 z w v) (hm : m ≤ n z t)
    (ha : ∀ j < m, arrival n z t j ∈ w) :
    ∃ cs q, Route n b 0 z w cs z q ∧ (m : ℤ) ≤ q := by
  induction h generalizing m with
  | leaf no =>
    cases m with
    | zero => exact ⟨[],0,.stop no,by simp⟩
    | succ m => exact (no _ (ha m (by omega)) (anchor_arrival hn b hm)).elim
  | @node y W u i g l v child ih =>
    obtain ⟨hr,hw,_⟩ := step_bounds g (y-i) l.hit
    have hh := ih (y-i) hr (m := m-1)
    rw [show i + (y-i) = y by omega] at hh
    have ha' : ∀ j < m-1, arrival n y t j ∈ Ioo 0 u := by
      intro j hj
      have hk : j+1 < m := by omega
      have hu := l.maximal _ (ha _ hk) (anchor_arrival hn b (hk.trans_le hm))
      exact ⟨(arrival_spec hn (by omega : j < n y t)).1.1,
        (arrival_order hn (Nat.lt_succ_self j) (hk.trans_le hm)).trans_le hu⟩
    obtain ⟨cs,q,hq,hpos⟩ := hh (by omega) ha'
    refine ⟨(y-i)::cs,weight g (y-i) (y-i)+q,.step l.mem l.fire l.hit l.maximal hr ?_,by omega⟩
    simpa using hq

end TetrominoDeposition.Cell
