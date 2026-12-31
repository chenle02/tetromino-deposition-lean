/-
Le Chen. L:mix-n-g02: while neither start sees an E launch,
both best scores move by the noise of their own site, and whether two best paths can meet does
not change. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.SetGainTarget
public import TetrominoDeposition.Mix.Bridge
public import TetrominoDeposition.Mix.NoiseValue

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time ring)
open Ages (Diagram)
open Mix.Bridge (stickyBridge)
open Cell (search_event)

section Route

variable {r : ℝ} {n : Counts} {w : Noise} {a s t : Time} {x y : ℤ} {c : List ℤ} {q : ℝ}

/-- A path from x at age t is a path from x at age s when x has no launch in between. -/
lemma quiet_route (hst : s ≤ t) (no : ∀ v ∈ Ioc s t, ¬ ring n x v) :
    NoiseRoute r n w a true t x c y q ↔ NoiseRoute r n w a true s x c y (q - (w x t - w x s)) := by
  have hw {v : Time} (hv : ring n x v) : v ∈ window true a t ↔ v ∈ window true a s :=
    ⟨fun h => ⟨h.1,le_of_not_gt fun k => no v ⟨k,h.2⟩ hv⟩,fun h => ⟨h.1,h.2.trans hst⟩⟩
  constructor
  · intro h
    cases h with
    | stop h0 =>
      convert NoiseRoute.stop (r := r) (n := n) (w := w) (a := a) (e := true) (t := s) (x := x)
        (fun v hv hr => h0 v ((hw hr).mpr hv) hr) using 1
      simp only [topValue, ite_true]; ring
    | step hu hit last hc tail =>
      convert NoiseRoute.step ((hw hit).mp hu) hit (fun v hv hr => last v ((hw hr).mpr hv) hr) hc
        tail using 1
      simp only [topValue, ite_true]; ring
  · generalize hz : q - (w x t - w x s) = z
    intro h
    cases h with
    | stop h0 =>
      convert NoiseRoute.stop (r := r) (n := n) (w := w) (a := a) (e := true) (t := t) (x := x)
        (fun v hv hr => h0 v ((hw hr).mp hv) hr) using 1
      simp only [topValue, ite_true] at hz ⊢; linarith
    | step hu hit last hc tail =>
      convert NoiseRoute.step ((hw hit).mpr hu) hit (fun v hv hr => last v ((hw hr).mp hv) hr) hc
        tail using 1
      simp only [topValue, ite_true] at hz ⊢; linarith

/-- A path that sees no launch stays at its site. -/
lemma quiet_stays (no : ∀ v ∈ Ioc a t, ¬ ring n x v) (h : NoiseRoute r n w a true t x c y q) :
    y = x := by
  cases h with
  | stop _ => rfl
  | step hu hit _ _ _ => exact absurd hit (no _ hu)

end Route

lemma greatest_shift {A B : Set ℝ} {k : ℝ} (h : ∀ z, z ∈ A ↔ z - k ∈ B) (q : ℝ) :
    IsGreatest A q ↔ IsGreatest B (q - k) := by
  refine and_congr (h q) ⟨fun u z hz => ?_,fun u z hz => ?_⟩
  · have := u ((h (z + k)).mpr (by rwa [add_sub_cancel_right]))
    linarith
  · have := u ((h z).mp hz)
    linarith

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- No E launch at the site y in the sticky time (s, s+v]. -/
def silent (s v : Time) (y : ℤ) : Set S := {ω | eClocks X ω y s = eClocks X ω y (s+v)}

/-- What the noise at y adds in (s, s+v]. -/
def silenceStep (s v : Time) (y : ℤ) (ω : S) : ℝ := sNoise X ω y (s+v) - sNoise X ω y s

/-- Some site at the cut a lies on a best path from 0 and on a best path from m, both started
at the age a + p. -/
def meetsAt (a p : ℝ) (m : ℕ) : Set S :=
  {ω | ∃ (i : ℤ) (q r : ℝ), X.HasScore a p 0 i 0 ω q ∧ X.HasScore a p 0 i m ω r ∧
    X.score 0 (a+p) 0 0 ω = X.score 0 a 0 i ω + q ∧ X.score 0 (a+p) 0 m ω = X.score 0 a 0 i ω + r}

lemma canMeet_eq (T : ℝ) (m : ℕ) : canMeet X T m = meetsAt X (T/2) (T/2) m := by
  rw [canMeet, meetsAt, add_halves]

/-- The shift of both scores under silence, on one full event for all ages and sites. -/
theorem silent_shift : ∀ᵐ ω ∂X.law, ∀ (a p v : Time) (y : ℤ), ω ∈ silent X (a+p) v y →
    X.score a (p+v) 0 y ω = X.score a p 0 y ω + silenceStep X (a+p) v y ω ∧
    ∀ (x : ℤ) (q : ℝ), X.HasScore a (p+v) 0 x y ω q ↔
      X.HasScore a p 0 x y ω (q - silenceStep X (a+p) v y ω) := by
  filter_upwards [(stickyBridge S X).2, search_event (stickyBridge S X).1.clocks]
    with ω hω hE a p v y hs
  have no : ∀ u ∈ Ioc (a+p) (a+p+v), ¬ ring (eClocks X ω) y u := count_quiet hE.1.1 hs
  have e : a + (p + v) = a + p + v := (add_assoc a p v).symm
  have hr (c x q) := quiet_route (r := X.d) (w := sNoise X ω) (a := a) (c := c) (y := x) (q := q)
    (le_self_add : a + p ≤ a + p + v) no
  constructor
  · have h1 := (hω.2 a (p+v) y 0).1
    have h2 := (hω.2 a p y 0).1
    rw [e] at h1
    push_cast at h1
    refine sub_eq_iff_eq_add.mp (IsGreatest.unique ((greatest_shift (k := silenceStep X (a+p) v y ω)
      (fun z => ?_) _).mp h1) h2)
    simp only [zero_mul, add_zero, mem_image]
    constructor
    · rintro ⟨⟨c,x,q⟩,h,rfl⟩; exact ⟨⟨c,x,_⟩,(hr c x q).mp h,rfl⟩
    · rintro ⟨⟨c,x,q⟩,h,hq⟩
      refine ⟨⟨c,x,z⟩,(hr c x z).mpr ?_,rfl⟩
      change q = _ at hq
      exact hq ▸ h
  · intro x q
    have h1 := (hω.2 a (p+v) y 0).2 x q
    have h2 := (hω.2 a p y 0).2 x (q - silenceStep X (a+p) v y ω)
    rw [e] at h1
    push_cast at h1
    rw [h1, h2]
    refine greatest_shift (fun z => ?_) _
    simp only [zero_mul, add_zero, mem_image]
    constructor
    · rintro ⟨⟨c,x',q⟩,⟨h,hx⟩,rfl⟩; exact ⟨⟨c,x',_⟩,⟨(hr c x' q).mp h,hx⟩,rfl⟩
    · rintro ⟨⟨c,x',q⟩,⟨h,hx⟩,hq⟩
      refine ⟨⟨c,x',z⟩,⟨(hr c x' z).mpr ?_,hx⟩,rfl⟩
      change q = _ at hq
      exact hq ▸ h

/-- Silence at both starts does not change whether two best paths can meet at the cut a, and the
gap moves by the noise of the two starts. -/
theorem silent_meets : ∀ᵐ ω ∂X.law, ∀ (a p v : Time) (m : ℕ), ω ∈ silent X (a+p) v 0 →
    ω ∈ silent X (a+p) v m → (ω ∈ meetsAt X a (p+v) m ↔ ω ∈ meetsAt X a p m) ∧
    priceGap X (a+p+v) m ω =
      priceGap X (a+p) m ω + (silenceStep X (a+p) v 0 ω - silenceStep X (a+p) v m ω) := by
  filter_upwards [silent_shift X] with ω hω a p v m h0 hm
  have full (y : ℤ) (hy : ω ∈ silent X (a+p) v y) :
      X.score 0 (a+p+v) 0 y ω = X.score 0 (a+p) 0 y ω + silenceStep X (a+p) v y ω := by
    have := (hω 0 (a+p) v y (by rwa [zero_add])).1
    rw [zero_add] at this
    exact_mod_cast this
  have e : (a : ℝ) + (p + v) = a + p + v := (add_assoc _ _ _).symm
  refine ⟨⟨?_,?_⟩,by rw [priceGap, priceGap, full 0 h0, full m hm]; ring⟩
  · rintro ⟨i,q,r,h1,h2,h3,h4⟩
    rw [e] at h3 h4
    refine ⟨i,_,_,((hω a p v 0 h0).2 i q).mp h1,((hω a p v m hm).2 i r).mp h2,?_,?_⟩
    · linarith [full 0 h0]
    · linarith [full m hm]
  · rintro ⟨i,q,r,h1,h2,h3,h4⟩
    refine ⟨i,q + silenceStep X (a+p) v 0 ω,r + silenceStep X (a+p) v m ω,
      ((hω a p v 0 h0).2 i _).mpr (by rwa [add_sub_cancel_right]),
      ((hω a p v m hm).2 i _).mpr (by rwa [add_sub_cancel_right]),?_,?_⟩
    · rw [e]; linarith [full 0 h0]
    · rw [e]; linarith [full m hm]

/-- Without a launch at either start down to the cut, separate starts do not meet. -/
theorem silent_apart : ∀ᵐ ω ∂X.law, ∀ (a p : Time) (m : ℕ), 1 ≤ m → ω ∈ silent X a p 0 →
    ω ∈ silent X a p m → ω ∉ meetsAt X a p m := by
  filter_upwards [(stickyBridge S X).2, search_event (stickyBridge S X).1.clocks]
    with ω hω hE a p m hm h0 h1
  rintro ⟨i,q,r,k0,k1,-,-⟩
  have stay (y : ℤ) (z : ℝ) (hy : ω ∈ silent X a p y) (k : X.HasScore a p 0 i y ω z) : i = y := by
    obtain ⟨⟨c,x,z'⟩,⟨hr,hx⟩,-⟩ := (((hω.2 a p y 0).2 i z).mp k).1
    exact hx ▸ quiet_stays (count_quiet hE.1.1 hy) hr
  have := stay 0 q h0 k0
  have := stay m r h1 k1
  omega

end TetrominoDeposition.Mix
