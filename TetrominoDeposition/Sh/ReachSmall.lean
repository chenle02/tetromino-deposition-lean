/-
Le Chen. P:sh-chord, U1: the reach over a short window with at most one ring near the output.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ReachPath
public import TetrominoDeposition.Graphical.Arrivals

@[expose] public section
noncomputable section

open Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Reach

open Graphical Cell Landing

variable {n : Counts} {b : Marks} {h u v : Time} {a c x y : ℤ} {k : ℕ} {e : Bool} {g : Mark}

/-- The anchors that can matter for the output y in a window with one ring. -/
def near (y : ℤ) : Finset ℤ := Finset.Icc (y-7) (y+4)

/-- The outward jump from the offset j when the mark g rings. -/
def jump (e : Bool) (g : Mark) (j : ℤ) : ℕ :=
  if j ∈ footprint g then
    if e then ((width g : ℤ) - 1 + chordEdge g - j).toNat else (j + chordEdge g).toNat
  else 0

lemma mark_facts : ∀ g : Mark,
    footprint g = Finset.Icc 0 ((width g : ℤ) - 1) ∧
    readers g = Finset.Icc (-(chordEdge g : ℤ)) ((width g : ℤ) - 1 + chordEdge g) ∧
    1 ≤ width g ∧ width g ≤ 4 ∧ chordEdge g ≤ 1 ∧ width g + chordEdge g ≤ 5 := by
  unfold chordEdge; decide +kernel

lemma ring_count (hn : regular n) (hr : ring n a u) (hu : u ≤ h) : n a h ≠ 0 :=
  (Nat.zero_le _ |>.trans_lt (arrival_of_ring hn hr hu).1).ne'

lemma not_covered (hn : regular n) (b : Marks) (hu : u ≤ h)
    (hz : ∀ a, x - 3 ≤ a → a ≤ x → n a h ≠ 0 → ¬ ring n a u) : ¬ cover n b x u := by
  rintro ⟨a,g,hf,hm⟩
  obtain ⟨m,-,-,m4,-,-⟩ := mark_facts g
  rw [m,Finset.mem_Icc] at hm
  exact hz a (by omega) (by omega) (ring_count hn hf.1 hu) hf.1

lemma still {w : Set Time} (hn : regular n) (hw : ∀ u ∈ w, u ≤ h) (y : ℤ)
    (hz : ∀ u ∈ w, ∀ a, y - 3 ≤ a → a ≤ y → n a h ≠ 0 → ¬ ring n a u) :
    (∃ cs q, Route n b 0 y w cs x q) ↔ x = y := by
  have hc : ∀ u ∈ w, ¬ cover n b y u := fun u hu => not_covered hn b (hw u hu) (hz u hu)
  constructor
  · rintro ⟨cs,q,hr⟩
    cases hr with
    | stop _ => rfl
    | step hu fire hit _ _ _ => exact (hc _ hu ⟨_,_,fire,hit⟩).elim
  · rintro rfl
    exact ⟨[],0,.stop hc⟩

lemma out_of (hn : good n) (hk : ∀ j : ℕ, reached n b 0 h (y + dir e * j) y ↔ j ≤ k) :
    out e n b 0 h y = k := by
  have hs := fun j : ℕ =>
    (out_spec (b := b) (y := y) (k := j) hn (zero_le : (0:Time) ≤ h) e).symm.trans (hk j)
  exact le_antisymm ((hs _).1 le_rfl) ((hs _).2 le_rfl)

/-- No ring: no move. -/
lemma out_none (hn : good n) (hz : ∀ a ∈ near y, n a h = 0) : out e n b 0 h y = 0 := by
  refine out_of hn fun j => ?_
  rw [iff_route,still (w := Ioc 0 h) hn.1 (h := h) (fun _ hu => hu.2) y]
  · cases e <;> simp [dir]
  · intro u _ a h1 h2 h3
    exact (h3 (hz a (by simp only [near,Finset.mem_Icc]; omega))).elim

/-- One ring near the output, at a: the end moves by the jump of its mark. -/
lemma out_one (hn : good n) (h1 : n a h = 1) (hz : ∀ c ∈ near y, c ≠ a → n c h = 0) :
    out e n b 0 h y = jump e (b (a,0)) (y-a) := by
  obtain ⟨mf,mr,w1,w4,e1,we⟩ := mark_facts (b (a,0))
  have ha : 0 < n a h := by omega
  obtain ⟨hr,hl⟩ := arrival_spec hn.1 ha
  set u := arrival n a h 0
  have hu : u ≤ h := arrival_horizon _ _ _ _
  have once : ∀ v ≤ h, ring n a v → v = u ∧ leftLim (n a) v = 0 := by
    intro v hv hrv
    obtain ⟨q1,q2⟩ := arrival_of_ring hn.1 hrv hv
    have q3 : leftLim (n a) v = 0 := by omega
    rw [q3] at q2
    exact ⟨q2.symm,q3⟩
  have only : ∀ c ∈ near y, ∀ v ≤ h, ring n c v → c = a := by
    intro c hc v hv hrv
    by_contra hne
    exact ring_count hn.1 hrv hv (hz c hc hne)
  by_cases hm : y - a ∈ footprint (b (a,0))
  · have hm' := hm
    rw [mf,Finset.mem_Icc] at hm'
    have key : ∀ x, reached n b 0 h x y ↔ x - a ∈ readers (b (a,0)) := by
      intro x
      have tail : ∀ c ∈ readers (b (a,0)), ∀ x,
          (∃ cs q, Route n b 0 (a+c) (Ioo 0 u) cs x q) ↔ x = a + c := by
        intro c hc x
        rw [mr,Finset.mem_Icc] at hc
        refine still (w := Ioo 0 u) hn.1 (h := h) (fun _ hv => hv.2.le.trans hu) _ ?_
        intro v hv i i1 i2 _ hi
        have hi' := only i (by simp only [near,Finset.mem_Icc]; omega) v (hv.2.le.trans hu) hi
        subst hi'
        exact hv.2.ne (once v (hv.2.le.trans hu) hi).1
      rw [iff_route]
      constructor
      · rintro ⟨cs,q,hq⟩
        cases hq with
        | stop none => exact (none u ⟨hr.1,hu⟩ ⟨a,_,⟨hr,by rw [hl]⟩,hm⟩).elim
        | @step _ _ v a' g' c rest _ q' hv fire hit last read ht =>
          have hh := hit
          rw [(mark_facts g').1,Finset.mem_Icc] at hh
          have w4' := (mark_facts g').2.2.2.1
          have ea := only a' (by simp only [near,Finset.mem_Icc]; omega) v hv.2 fire.1
          subst ea
          obtain ⟨ev,el⟩ := once v hv.2 fire.1
          have eg : g' = b (a',0) := by rw [← fire.2,el]
          subst eg
          rw [ev] at ht
          have := (tail c read x).1 ⟨_,_,ht⟩
          rwa [this,add_sub_cancel_left]
      · intro hx
        obtain ⟨cs,q,hq⟩ := (tail _ hx x).2 (by ring)
        refine ⟨_,_,.step (u := u) ⟨hr.1,hu⟩ ⟨hr,by rw [hl]⟩ hm ?_ hx hq⟩
        rintro v hv ⟨a',g',fire,hit⟩
        rw [(mark_facts g').1,Finset.mem_Icc] at hit
        have w4' := (mark_facts g').2.2.2.1
        have ea := only a' (by simp only [near,Finset.mem_Icc]; omega) v hv.2 fire.1
        subst ea
        exact (once v hv.2 fire.1).1.le
    refine out_of hn fun j => ?_
    rw [key,mr,Finset.mem_Icc,jump,ite_eq_left hm]
    cases e
    · simp only [dir,Bool.false_eq_true,ite_false]; omega
    · simp only [dir,ite_true]; omega
  · rw [jump,ite_eq_right hm]
    refine out_of hn fun j => ?_
    have hc : ∀ v ∈ Ioc 0 h, ¬ cover n b y v := by
      rintro v hv ⟨a',g',fire,hit⟩
      have hh := hit
      rw [(mark_facts g').1,Finset.mem_Icc] at hh
      have w4' := (mark_facts g').2.2.2.1
      have ea := only a' (by simp only [near,Finset.mem_Icc]; omega) v hv.2 fire.1
      subst ea
      have eg : g' = b (a',0) := by rw [← fire.2,(once v hv.2 fire.1).2]
      exact hm (eg ▸ hit)
    rw [iff_route]
    constructor
    · rintro ⟨cs,q,hq⟩
      cases hq' : j with
      | zero => exact le_rfl
      | succ j =>
        subst hq'
        generalize hx : y + dir e * ((j+1 : ℕ) : ℤ) = x at hq
        cases hq with
        | stop _ => cases e <;> simp [dir] at hx <;> omega
        | step hv fire hit _ _ _ => exact (hc _ hv ⟨_,_,fire,hit⟩).elim
    · intro hj
      obtain rfl : j = 0 := by omega
      exact ⟨[],0,by simpa using Route.stop hc⟩

end TetrominoDeposition.Sh.Reach
