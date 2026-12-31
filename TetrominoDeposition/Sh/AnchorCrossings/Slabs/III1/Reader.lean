/-
Le Chen. III.1, Chapter 20. Adapted from Ring/Join/Routes.lean and
Ring/ConditionalBox/ReaderRoute.lean for the square word length.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III1.Selector
public import TetrominoDeposition.Ring.ConditionalBox.ReaderRoute
public import TetrominoDeposition.Ring.ConfinedLaw.LocalLaw

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Slab.III1
open Graphical Cell
open Ring.Join hiding routeSet routeSet_meas step_route

/-- Read an actual word of the stated length. The integer q in Route
counts stays, so it must be kept distinct from the length tested here. -/
def wordTest (l : Time) (z Q : ℤ) (x : Catalogue) : Prop :=
  Ring.Confined.localData univ 0 l id x.1 (fun p => (x.2 p).2) ∈
    Ring.Box.routeTest univ 0 l (fun a b _ cs => a = 0 ∧ b = z ∧ Q = (cs.length : ℤ))

lemma wordTest_meas (l : Time) (z Q : ℤ) :
    MeasurableSet {x : Catalogue | wordTest l z Q x} := by
  have hm : Measurable (fun x : Catalogue => (x.1, fun p => (x.2 p).2)) :=
    measurable_fst.prodMk (Measurable.of_eval fun p =>
      measurable_snd.comp ((measurable_pi_apply p).comp measurable_snd))
  exact ((Ring.Confined.localData_meas univ 0 l id).comp hm)
    (Ring.Box.routeTest_meas _ _ _ (fun a b _ cs => a = 0 ∧ b = z ∧ Q = (cs.length : ℤ)))

lemma wordTest_iff {l : Time} {z Q : ℤ} {n : Counts} {b : Bits} (hn : regular n) :
    wordTest l z Q (n, marks b) ↔
      ∃ cs q, Route n (marks b) 0 0 (Ioc 0 l) cs z q ∧ Q = (cs.length : ℤ) := by
  change Ring.Confined.localData univ 0 l id n b ∈ Ring.Box.routeTest univ 0 l
    (fun a b _ cs => a = 0 ∧ b = z ∧ Q = (cs.length : ℤ)) ↔ _
  rw [Ring.Box.routeTest_iff _ _ _ _ _ _ hn]
  constructor
  · rintro ⟨_,_,q,cs,_,h,rfl,rfl,eq⟩
    exact ⟨cs,q,h,eq⟩
  · rintro ⟨cs,q,h,eq⟩
    exact ⟨0,z,q,cs,subset_univ _,h,rfl,rfl,eq⟩

/-- The route event of a choice F at duration l: for both signs, some route of the
data from the output 0 at l to the input Z at 0 has length Q. -/
def routeSet (F : Bool → Catalogue × ℝ → ℤ × ℤ) (l : Time) : Set (Catalogue × ℝ) :=
  {d | ∀ τ, wordTest l (F τ d).1 (F τ d).2 d.1}

lemma routeSet_meas {F : Bool → Catalogue × ℝ → ℤ × ℤ} (hF : ∀ τ, Measurable (F τ)) (l : Time) :
    MeasurableSet (routeSet F l) := by
  have e : routeSet F l = ⋂ τ, ⋃ o : ℤ × ℤ,
      (F τ ⁻¹' {o}) ∩ (Prod.fst ⁻¹' {r | wordTest l o.1 o.2 r}) := by
    ext d
    simp only [routeSet, mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff, mem_preimage,
      mem_singleton_iff]
    exact forall_congr' fun τ => ⟨fun h => ⟨_, rfl, h⟩, fun ⟨o, ho, h⟩ => ho ▸ h⟩
  rw [e]
  exact MeasurableSet.iInter fun τ => MeasurableSet.iUnion fun o =>
    ((hF τ) (measurableSet_singleton o)).inter (measurable_fst (wordTest_meas _ _ _))

/-- Translation changes neither the word nor its price. -/
lemma step_route {n : Counts} {m : Bits} (hn : good n) {p : ℤ} (hp : good (shift p n))
    (a l : Time) {Z Q : ℤ}
    (h : wordTest l Z Q (resumeAt a (shiftCat p (n, marks m)))) :
    ∃ cs q, Route n (marks m) a p (Ioc a (a + l)) cs (p + Z) q ∧ Q = (cs.length : ℤ) := by
  let b := marks m
  have hg := elapsed_good hp a
  obtain ⟨cs,q,hr,hq⟩ := (wordTest_iff (l := l) (z := Z) (Q := Q)
    (b := resumeBits a (shift p n) (m ∘ bitShift p)) hg.1).mp h
  have h1 := route_shift (n := (resumeAt a (n, b)).1) (b := (resumeAt a (n, b)).2) p hr
  have h2 := ((resume_routes hn a b).2 (win l) (0 + p) cs (Z + p) q).mp h1
  simp only [win, add_zero, zero_add] at h2
  exact ⟨cs, q, by rwa [add_comm Z p] at h2, hq⟩

end TetrominoDeposition.Sh.Crossing.Slab.III1
