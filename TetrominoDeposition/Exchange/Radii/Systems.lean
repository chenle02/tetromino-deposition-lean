/-
Le Chen. The system of one copy at its cut. Its weights are those of the physical family,
its axis after an exchange is the assignment of X10, and it is admissible. Book, Chapter 16.
The copy false of the weights is the first one; it is the side true of a pair of axes.
-/
module

public import TetrominoDeposition.Exchange.RadiiTarget
public import TetrominoDeposition.Exchange.Radii.Algebra
public import TetrominoDeposition.Exchange.Radii.Clean
import TetrominoDeposition.Cell.ColourJumps

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Variables
open Cell (AxisZ Horizon)
open Graphical (Counts)
open Match (hole assigned)

/-- The clock and the cut of the copy k. -/
def clockAt (z : Pairs) (k : Bool) : Clock := if k then z.2.2 else z.2.1
def cutAt (z : Pairs) (k : Bool) : Cut := if k then z.1.2 else z.1.1

/-- The system of the copy k, for the lists l and the horizon A. -/
def systemAt (C : ℝ → ℤ → AxisZ → AxisZ) (A : ℝ) (N : Clock → Counts) (B : Clock → Cell.Bits)
    (l : Bool → Ordered.Offers) (z : Pairs) (k : Bool) : System :=
  ⟨N (clockAt z k), B (clockAt z k), A, l k, cutAt z k, Variables.side (!k) (view C A z)⟩

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {N : Clock → Counts} {B : Clock → Cell.Bits}
  {l : Bool → Ordered.Offers}

/-- The weights of the pair, at a clock of the good set. -/
lemma paired_system {μ : Measure Clock} {α ζ g b₀ : ℝ} {W : ℕ → ℝ} {good : Set Clock}
    {bad : ℕ → Ordered.Offers → Set (Cut × Clock)} {n : ℕ} {z : Pairs} {k : Bool}
    (h : clockAt z k ∈ good) :
    let F := priceFamily N B α W ζ g good
    let s := systemAt C (F.N n) N B l z k
    Ordered.paired (F.experiment μ b₀ bad n (l false)) (F.experiment μ b₀ bad n (l true)) z k =
      (s.capped (Real.log (2+n) ^ b₀), s.meeting) := by
  intro F s
  cases k
  · have h' : z.2.1 ∈ good := h
    simp only [Ordered.paired, Bool.false_eq_true, ite_false, Family.experiment, F,
      Ordered.rearrange, priceFamily, ite_eq_left h']
    rfl
  · have h' : z.2.2 ∈ good := h
    simp only [Ordered.paired, ite_true, Family.experiment, F,
      Ordered.rearrange, priceFamily, ite_eq_left h']
    rfl

/-- The point whose copy k has the interior of the copy i. -/
def arrange (swap : Horizon → Pairs → Pairs) (c : Horizon) (z : Pairs) (k i : Bool) : Pairs :=
  if k = i then z else swap c z

lemma value_arrange {swap : Horizon → Pairs → Pairs} {w : Ordered.Weights Pairs} {c : Horizon}
    (z : Pairs) (k i : Bool) : value swap w c z k i = w (arrange swap c z k i) k := by
  unfold value arrange; split_ifs <;> rfl

/-- The exchange keeps the cuts. The axis of the copy k is the assignment (k,i). -/
lemma arrange_axis {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
    {fill : Horizon → Pairs → Clock × Clock → Pairs} (op : Operations C A G swap fill)
    {S : Scales} {r D : ℝ} {z : Pairs} (hz : z ∈ G) (k i : Bool) :
    (systemAt C A N B l (arrange swap (hole S r D 1) z k i) k).axis =
      assigned S r D (view C A z) (!k) (!i) := by
  by_cases h : k = i
  · subst h; simp [systemAt, arrange, assigned]
  · simp [systemAt, arrange, assigned, h, (op.swap_good _ z hz).2]

lemma arrange_good {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
    {fill : Horizon → Pairs → Clock × Clock → Pairs} (op : Operations C A G swap fill)
    {c : Horizon} {z : Pairs} (hz : z ∈ G) (k i : Bool) : arrange swap c z k i ∈ G := by
  unfold arrange; split_ifs
  · exact hz
  · exact (op.swap_good _ z hz).1

/-- The backward half of a clock, read from the counts, at the times before zero. -/
lemma launch_back {X : Clock} (h : X.1.2 = Cell.stored N B X) {t : ℝ} (ht : t ≤ 0)
    (k : Cell.Tag) :
    Launch X.1 t k ↔ Launch (0, Cell.storeField (Cell.fieldOf (N X) (B X))) t k := by
  simp only [Launch, ite_eq_right (not_lt.2 ht), h]
  rfl

/-- The system is admissible at almost every point: at the good clocks, inside the horizon. -/
theorem system_admissible {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
    {fill : Horizon → Pairs → Clock × Clock → Pairs} (hC : Translates C)
    (op : Operations C A G swap fill) {z : Pairs} (hz : z ∈ G) {k : Bool}
    (hh : (clockAt z k).1.2 = Cell.stored N B (clockAt z k))
    (ht : 0 < (cutAt z k).1) (ht' : (cutAt z k).1 < A)
    (hn : Graphical.good (N (clockAt z k)))
    (h0 : ∀ i, ¬ Graphical.ring (N (clockAt z k)) i 0)
    (hA : ∀ i, ¬ Graphical.ring (N (clockAt z k)) i A.toNNReal) :
    (systemAt C A N B l z k).Admissible := by
  have hr : 0 < A - (cutAt z k).1 := sub_pos.2 ht'
  have q : ∀ e, ¬ Launch (clockAt z k).1 ((cutAt z k).1 - A) e := by
    intro e
    cases k
    · exact (op.quiet z hz e).1
    · exact (op.quiet z hz e).2
  have hq : ∀ i, ¬ Graphical.ring (N (clockAt z k)) i (A - (cutAt z k).1).toNNReal := by
    intro i hi
    obtain ⟨e, h1⟩ : ∃ e, Graphical.ring (Cell.stream e (N (clockAt z k)) (B (clockAt z k))) i
        (A - (cutAt z k).1).toNNReal := ⟨_, (Cell.stream_ring hn.1 _ _).2 ⟨hi, rfl⟩⟩
    refine q (i, e) ((launch_back hh (by linarith) _).2 ?_)
    simp only [Launch, ite_eq_right (not_lt.2 (by linarith : (cutAt z k).1 - A ≤ 0)),
      Cell.storeField, Cell.fieldOf, Int.toNat_natCast, abs_sub_comm (cutAt z k).1 A,
      abs_of_pos hr]
    exact h1
  have hx : (systemAt C A N B l z k).axis = C ((cutAt z k).1 - A) (cutAt z k).2 (clockAt z k) := by
    cases k <;> rfl
  refine ⟨⟨ht, ht'⟩, hn, ?_, fun t i e h1 h2 => ?_⟩
  · rintro i t (rfl | rfl | rfl)
    · rw [Real.toNNReal_zero]; exact h0 i
    · exact hq i
    · exact hA i
  · have h3 : t < A - (cutAt z k).1 := h2
    rw [hx, (hC _ _ _ (clockAt z k).2).2]
    have e1 : t + ((cutAt z k).1 - A) = t - (A - (cutAt z k).1) := by ring
    rw [e1, launch_back hh (by linarith)]
    refine ⟨And.right, fun h => ⟨fun h4 => ?_, h⟩⟩
    have h5 : Launch (clockAt z k).1 (t - (A - (cutAt z k).1)) (i + (cutAt z k).2, e) :=
      (launch_back hh (by linarith) _).2 h
    rw [← e1, h4, zero_add] at h5
    exact q _ h5

end TetrominoDeposition.Exchange.Radii
