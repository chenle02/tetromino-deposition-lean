/-
T:sh-order, P:sh-chord, K3. Reflect each physical route. See Cell/ReflectRoute.lean and ReflectScore.lean.
-/
module

public import TetrominoDeposition.Sh.Mirror.Target
public import TetrominoDeposition.Cell.ReflectScore

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Mirror

open Graphical Cell Landing

def offset (g : Mark) (i : ℤ) : ℤ := (width g : ℤ) - 1 - i

/- The contact computation is on actual offsets, for both contact rules. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
lemma local_turn : ∀ g : Mark, ∀ i ∈ footprint g,
    offset g i ∈ footprint (mark g) ∧ ∀ c ∈ readers g,
      offset g c ∈ readers (mark g) ∧
      weight (mark g) (offset g i) (offset g c) = weight g i c := by
  decide

lemma offset_eq (a y : ℤ) (g : Mark) : -y - anchor a g = offset g (y-a) := by
  unfold anchor offset
  omega

def Reversed (n : Counts) (b : Marks) (m : Counts) (d : Marks) : Prop :=
  ∀ a t g, fires n b a t g ↔ fires m d (anchor a g) t (mark g)

variable {n m : Counts} {b d : Marks} {a y x q : ℤ} {s t : Time}
  {w : Set Time} {cs : List ℤ} {g : Mark}
universe v

lemma Reversed.swap (h : Reversed n b m d) (hc : ClockReflection.{v}) : Reversed m d n b := by
  intro a t g
  have e : anchor (anchor a g) (mark g) = a := by
    unfold anchor
    rw [(hc.1 g).2.2.1]
    omega
  simpa only [e, (hc.1 g).1] using (h (anchor a g) t (mark g)).symm

lemma Reversed.image (h : Reversed n b m d) (hy : cover n b y t) : cover m d (-y) t := by
  obtain ⟨a, e, hf, hi⟩ := hy
  exact ⟨anchor a e, mark e, (h a t e).mp hf, by
    rw [offset_eq]
    exact (local_turn e _ hi).1⟩

/-- The offset map can vary at every step. Preserve the endpoint and
weight and allow the reflected predecessor list to depend on the route. -/
lemma Reversed.route (h : Reversed n b m d) (hc : ClockReflection.{v})
    (p : Route n b s y w cs x q) : ∃ ds, Route m d s (-y) w ds (-x) q := by
  have back (z : ℤ) (u : Time) (hz : cover m d (-z) u) : cover n b z u := by
    simpa only [neg_neg] using (h.swap hc).image hz
  induction p with
  | stop no => exact ⟨[], .stop fun u hu he => no u hu (back _ _ he)⟩
  | @step y w u a e c rest x k hu hf hit last read _ ih =>
    obtain ⟨ds, hd⟩ := ih
    obtain ⟨hr, hw⟩ := (local_turn e _ hit).2 c read
    have hit' : -y - anchor a e ∈ footprint (mark e) := by
      rw [offset_eq]
      exact (local_turn e _ hit).1
    have last' : ∀ v ∈ w, cover m d (-y) v → v ≤ u :=
      fun v hv he => last v hv (back _ _ he)
    have tail : Route m d s (anchor a e + offset e c) (Ioo s u) ds (-x) k := by
      rw [show anchor a e + offset e c = -(a+c) by unfold anchor offset; omega]
      exact hd
    have step := Route.step hu ((h _ _ _).mp hf) hit' last' hr tail
    exact ⟨_, by simpa only [offset_eq, hw] using step⟩

lemma Reversed.passage_eq (h : Reversed n b m d) (hc : ClockReflection.{v}) (s t : Time)
    (x y : ℤ) : passage n b s t x y = passage m d s t (-x) (-y) := by
  have eq : weightsAt n b s t x y = weightsAt m d s t (-x) (-y) := by
    ext k
    constructor
    · rintro ⟨_, p⟩
      exact h.route hc p
    · rintro ⟨_, p⟩
      change ∃ ds, Route n b s y (Ioc s t) ds x k
      simpa only [neg_neg] using (h.swap hc).route hc p
  unfold passage
  rw [eq]

lemma Reversed.score (h : Reversed n b m d) (hc : ClockReflection.{v}) (y : ℤ)
    (v : Window) (u : ℝ) :
    lineScore n b y v .output u = lineScore m d (-y) v .output (-u) := by
  have he (i k : ℤ) : (i,k) ∈ choices n b y v .output ↔ (-i,k) ∈ choices m d (-y) v .output := by
    simp [choices, h.passage_eq hc, EndFixed.start, EndFixed.finish, add_comm]
  unfold lineScore
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨⟨i,k⟩,hi,rfl⟩
    exact ⟨(-i,k), (he i k).mp hi, (reflect_pay _ _ _ _).symm⟩
  · rintro ⟨⟨i,k⟩,hi,rfl⟩
    refine ⟨(-i,k), (he (-i) k).mpr (by simpa only [neg_neg]), ?_⟩
    simpa only [neg_neg] using reflect_pay .output u (-i) k

def Same (n : Counts) (b : Marks) (m : Counts) (d : Marks) : Prop :=
  ∀ a t g, fires n b a t g ↔ fires m d a t g

lemma Same.route (h : Same n b m d) (p : Route n b s y w cs x q) : Route m d s y w cs x q := by
  have back (z : ℤ) (u : Time) (hz : cover m d z u) : cover n b z u := by
    obtain ⟨a,e,hf,hi⟩ := hz
    exact ⟨a,e,(h _ _ _).mpr hf,hi⟩
  induction p with
  | stop no => exact .stop fun u hu he => no u hu (back _ _ he)
  | step hu hf hit last read _ ih =>
    exact .step hu ((h _ _ _).mp hf) hit (fun v hv he => last v hv (back _ _ he)) read ih

/-- Unused tape entries do not enter the passage supremum. -/
lemma Same.score (h : Same n b m d) (y : ℤ) (v : Window) (u : ℝ) :
    lineScore n b y v .output u = lineScore m d y v .output u := by
  have hb : Same m d n b := fun a t e => (h a t e).symm
  have eq (s t : Time) (x y : ℤ) : weightsAt n b s t x y = weightsAt m d s t x y := by
    ext k
    exact ⟨fun ⟨l, p⟩ => ⟨l, h.route p⟩, fun ⟨l, p⟩ => ⟨l, hb.route p⟩⟩
  have ep (s t : Time) (x y : ℤ) : passage n b s t x y = passage m d s t x y := by
    unfold passage
    rw [eq]
  simp only [lineScore, choices, ep]

end TetrominoDeposition.Sh.Mirror
