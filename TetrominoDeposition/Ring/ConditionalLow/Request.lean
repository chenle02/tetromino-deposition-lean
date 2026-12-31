/-
Le Chen. Countably many sufficient launch sequences for a path. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLow.Target
public import TetrominoDeposition.Cell.AssociationClosure
public import TetrominoDeposition.Ring.ConfinedLaw.Indices
import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Shortfall

open Graphical Confined Box Lift

def stamp (r : ℚ) : Time := (r:ℝ).toNNReal

lemma between {a b : Time} (h : a < b) : ∃ r : ℚ, a < stamp r ∧ stamp r < b := by
  obtain ⟨r,hl,hr⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr h)
  have h0 := a.coe_nonneg.trans hl.le
  rw [← Real.coe_toNNReal (r:ℝ) h0] at hl hr
  exact ⟨r,NNReal.coe_lt_coe.mp hl,NNReal.coe_lt_coe.mp hr⟩

/-- Request one colour in each successive time bin, latest first.
Other launches may occur in the same bins. -/
def request (X : Cell.ClockField) (s : Time) : List ℤ → Time → ℤ → ℤ → Prop
  | [], _, _, q => q = 0
  | c :: cs, t, x, q =>
      ∃ (e : Bool) (r : ℚ),
        c ∈ readers (Cell.cell e) ∧ s ≤ stamp r ∧ stamp r < t ∧
        X (x,e) (stamp r) < X (x,e) t ∧
        request X s cs (stamp r) (x+c) (q - weight (Cell.cell e) 0 c)

lemma request_meas (s : Time) (cs : List ℤ) (t : Time) (x q : ℤ) :
    MeasurableSet {X | request X s cs t x q} := by
  induction cs generalizing t x q with
  | nil => simp only [request]; exact test_const _
  | cons c cs ih =>
    simp only [request]
    refine test_exists fun e => test_exists fun r => ?_
    simp only [ofPred_and]
    refine (test_const _).inter
      ((test_const _).inter ((test_const _).inter (MeasurableSet.inter ?_ (ih _ _ _))))
    exact measurableSet_lt (measurable_pi_apply (x,e)).eval (measurable_pi_apply (x,e)).eval

/-- Insertion preserves every specified launch sequence. This statement
holds for arbitrary count fields, even if the new time was occupied. -/
lemma request_insert (p : Cell.Tag) (u : Time) {X : Cell.ClockField} {s t : Time}
    {x q : ℤ} {cs : List ℤ} (h : request X s cs t x q) :
    request (Cell.insertAt p u X) s cs t x q := by
  induction cs generalizing t x q with
  | nil => simpa only [request] using h
  | cons c cs ih =>
    rw [request] at h ⊢
    obtain ⟨e,r,hc,hs,ht,hg,tail⟩ := h
    refine ⟨e,r,hc,hs,ht,?_,ih tail⟩
    unfold Cell.insertAt
    split
    · next hp =>
      rw [ite_eq_left (And.intro hp.1 (hp.2.trans ht.le))]
      exact Nat.add_lt_add_right hg _
    · exact (Nat.add_zero _).trans_lt (hg.trans_le (Nat.le_add_right _ _))

/-- Separate the first step of the earlier route from the present launch
by one rational cut. No rationality of the actual times is assumed. -/
lemma request_of_route {n : Counts} {m : Cell.Bits} (hn : regular n)
    {s : Time} {x y q : ℤ} {w : Set Time} {cs : List ℤ}
    (h : Route n (Cell.marks m) s x w cs y q) (hw : w ⊆ Ioi s) :
    ∃ a : Time, (a = s ∨ a ∈ w) ∧ ∀ t ≥ a, request (Cell.fieldOf n m) s cs t x q := by
  induction h with
  | stop => exact ⟨s,.inl rfl,fun _ _ => by rw [request]⟩
  | @step x w u z g c cs y q hu hf hit _ read tail ih =>
    rcases hf with ⟨hr,rfl⟩
    rw [Cell.marks,(Cell.cell_data _).1,Finset.mem_singleton,sub_eq_zero] at hit
    subst z
    obtain ⟨a,ha,ih'⟩ := ih Ioo_subset_Ioi_self
    have hau : a < u := ha.elim (fun eq => eq.symm ▸ hw hu) (fun hi => hi.2)
    have hsa : s ≤ a := ha.elim (fun eq => eq.ge) (fun hi => hi.1.le)
    obtain ⟨r,hl,hd⟩ := between hau
    let e := m (x,leftLim (n x) u)
    have hreg := ((Cell.decomposition n hn m).2 e).1
    have fire := (Cell.stream_ring hn m e).mpr ⟨hr,rfl⟩
    refine ⟨u,.inr hu,fun t ht => ?_⟩
    rw [request]
    refine ⟨e,r,read,hsa.trans hl.le,hd.trans_le ht,?_,?_⟩
    · exact ((hreg x).2.1.le_leftLim hd).trans_lt (fire.2.trans_le ((hreg x).2.1 ht))
    · rw [sub_self]
      change request _ s cs (stamp r) (x+c)
        (weight (Cell.cell e) 0 c + q - weight (Cell.cell e) 0 c)
      rw [add_sub_cancel_left]
      exact ih' _ hl.le

end TetrominoDeposition.Ring.Shortfall
