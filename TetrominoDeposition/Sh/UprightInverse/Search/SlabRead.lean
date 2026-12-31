/-
Le Chen. I9c, strict doubling. Book, Chapter 20. Adapted from SQ1 Q11,
Sh/Duration/SlabRead.lean.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.EndpointBound
public import TetrominoDeposition.Cell.PhysicalModulusBridge

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical Cell Cell.PhysicalModulus

variable {n : Counts} {a e t : Time} {x y : ℤ} {q : ℝ}

lemma best_after (hn : good n) (a t : Time) (x y : ℤ) :
    best (3/4) (elapsed a n) full 0 t x y = best (3/4) n full a (a+t) x y := by
  have hv : valuesAt (3/4) (elapsed a n) full 0 t x y = valuesAt (3/4) n full a (a+t) x y := by
    ext v
    apply exists_congr
    intro cs
    apply and_congr_left'
    apply exists_congr
    intro q
    have he := (resume_routes hn a (marks full)).2 (initialWindow t) y cs x q
    simp only [initialWindow,add_zero] at he
    exact he
  unfold best
  rw [hv]

lemma best_before (n : Counts) (hat : a+t ≤ e) (x y : ℤ) :
    best (3/4) (stopped n (marks full) e).1 full a (a+t) x y = best (3/4) n full a (a+t) x y := by
  let m := (stopped n (marks full) e).1
  have hf : ∀ r : Time, 0 < r → r ≤ e → ∀ i g,
      fires m (marks full) i r g ↔ fires n (marks full) i r g := by
    intro r _ hre i g
    unfold fires m
    rw [stopped_ring_iff _ _ _ _ _ hre, stopped_leftLim _ _ _ _ _ hre]
  have hc : ∀ r : Time, 0 < r → r ≤ e → ∀ i,
      cover m (marks full) i r ↔ cover n (marks full) i r := by
    intro r hr hre i
    exact exists_congr fun j => exists_congr fun g => and_congr (hf r hr hre j g) Iff.rfl
  have hv : valuesAt (3/4) m full a (a+t) x y = valuesAt (3/4) n full a (a+t) x y := by
    ext v
    exact exists_congr fun _ => and_congr (exists_congr fun _ =>
      route_congr_of_fires_le_iff hf hc (fun _ h => h.1) (fun _ h => h.2.trans hat)) Iff.rfl
  unfold best
  rw [show valuesAt (3/4) (stopped n (marks full) e).1 full a (a+t) x y = _ from hv]

/-- Stopping the old field anywhere beyond the slab does not alter its test. -/
def LocalTest (t : Time) (S : Set Counts) : Prop :=
  MeasurableSet S ∧ ∀ n, good n → ∀ a e : Time, a + t ≤ e →
    (elapsed a (stopped n (marks full) e).1 ∈ S ↔ elapsed a n ∈ S)

lemma LocalTest.inter {S T : Set Counts} (h : LocalTest t S) (h' : LocalTest t T) :
    LocalTest t (S ∩ T) :=
  ⟨h.1.inter h'.1,fun n hn a e he => and_congr (h.2 n hn a e he) (h'.2 n hn a e he)⟩

lemma endpoint_local (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) :
    LocalTest t (endpointEvent t J R) := by
  refine ⟨endpointEvent_meas _ _ _,?_⟩
  intro n hn a e he
  have hs := good_stopped hn (marks full) e
  rw [endpointEvent_iff (elapsed_good hs a), endpointEvent_iff (elapsed_good hn a)]
  unfold endpointBound
  simp only [best_after hs, best_before _ he, best_after hn]

end TetrominoDeposition.Sh.Upright.Inverse.Search
