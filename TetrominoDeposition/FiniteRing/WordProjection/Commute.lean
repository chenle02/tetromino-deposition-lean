/-
Le Chen. L:word-projection. Overlap of translates and moving exterior launches ahead of the
prescribed list. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.WordProjectionTarget
public import TetrominoDeposition.Ring.Dynamics

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Test

open MeasureTheory Graphical TetrominoDeposition.Ring

variable {L : ℕ} {fast slow : List (Letter L)} {S P : Finset (ZMod L)}

def inRegion (P : Finset (ZMod L)) (z : ZMod L) (a : Letter L) : Bool :=
  decide (a.1-z ∈ P)

lemma region_card (W : WordPair fast slow S P) : P.card ≤ 20 := by
  obtain ⟨lo,hi,_,hl,rfl⟩ := W.2.2.2.2.2.1
  unfold band
  refine Finset.card_image_le.trans ?_
  rw [Int.card_Icc]
  omega

/-- Count possible differences of two anchors in the interval before reduction
modulo L. This bound also holds when multiple differences give the same residue. -/
lemma overlap_card [NeZero L] (W : WordPair fast slow S P) (z : ZMod L) :
    (Finset.univ.filter (fun z' : ZMod L => ∃ x : ZMod L, x-z ∈ P ∧ x-z' ∈ P)).card ≤ 39 := by
  obtain ⟨lo,hi,_,hl,hP⟩ := W.2.2.2.2.2.1
  refine le_trans (b := (band L (-19) 19).card) ?_ ?_
  · refine Finset.card_le_card_of_injOn (fun z' => z'-z) ?_
      (fun _ _ _ _ he => sub_left_injective he)
    intro z' hz'
    obtain ⟨x,hx,hx'⟩ := (Finset.mem_filter.mp hz').2
    rw [hP] at hx hx'
    obtain ⟨i,hi',ei⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp hx'
    rw [Finset.mem_Icc] at hi' hj
    refine Finset.mem_image.mpr ⟨i-j, Finset.mem_Icc.mpr (by omega), ?_⟩
    rw [Int.cast_sub, ei, ej, sub_sub_sub_cancel_left]
  · unfold band
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]
    norm_num

private lemma untouched {a : Letter L} {x : ZMod L} (f : Surface L) (h : ¬ touches a x) :
    launch f a x = f x :=
  off_foot a f x fun j hj he => h ⟨j,Or.inr hj,he⟩

private lemma swap_at_write {a p : Letter L} (ha : Landing.width a.2 < L)
    (hd : ∀ x, touches a x → ¬ touches p x) (f : Surface L) {j : ℤ}
    (hj : j ∈ footprint a.2) :
    launch (launch f a) p (a.1+j) = launch (launch f p) a (a.1+j) := by
  rw [untouched (launch f a) (hd _ ⟨j,Or.inr hj,rfl⟩), on_foot ha hj, on_foot ha hj]
  exact Cell.reads_real _ _ hj _ _ fun k hk =>
    (untouched f (hd _ ⟨k,Or.inl hk,rfl⟩)).symm

private lemma swap {a p : Letter L} (ha : Landing.width a.2 < L)
    (hp : Landing.width p.2 < L) (hd : ∀ x, touches a x → ¬ touches p x) (f : Surface L) :
    launch (launch f a) p = launch (launch f p) a := by
  funext x
  by_cases h : ∃ j ∈ footprint a.2, a.1+j = x
  · obtain ⟨j,hj,rfl⟩ := h
    exact swap_at_write ha hd f hj
  by_cases h' : ∃ k ∈ footprint p.2, p.1+k = x
  · obtain ⟨k,hk,rfl⟩ := h'
    exact (swap_at_write hp (fun y hy hx => hd y hx hy) f hk).symm
  push Not at h h'
  rw [off_foot p _ x h', off_foot a _ x h, off_foot a _ x h, off_foot p _ x h']

private lemma run_cons (a : Letter L) (b : List (Letter L)) (f : Surface L) :
    run (a :: b) f = run b (launch f a) := rfl

private lemma pass {a : Letter L} {b : List (Letter L)}
    (hc : ∀ p ∈ b, ∀ f, launch (launch f a) p = launch (launch f p) a) (f : Surface L) :
    run b (launch f a) = launch (run b f) a := by
  induction b generalizing f with
  | nil => rfl
  | cons p b ih =>
    rw [run_cons, run_cons, hc p List.mem_cons_self f]
    exact ih (fun q hq => hc q (List.mem_cons_of_mem p hq)) _

private lemma partition (r : Letter L → Bool) (b : List (Letter L))
    (hc : ∀ a ∈ b, r a = true → ∀ p ∈ b, r p = false →
      ∀ f, launch (launch f a) p = launch (launch f p) a) (f : Surface L) :
    run b f = run (b.filter r) (run (b.filter fun p => !(r p)) f) := by
  induction b generalizing f with
  | nil => rfl
  | cons a b ih =>
    have step := ih (fun p hp hr q hq =>
      hc p (List.mem_cons_of_mem a hp) hr q (List.mem_cons_of_mem a hq)) (launch f a)
    cases ha : r a with
    | false => simpa [List.filter_cons, ha, run_cons] using step
    | true =>
      have he : run (b.filter fun p => !(r p)) (launch f a) =
          launch (run (b.filter fun p => !(r p)) f) a := by
        refine pass ?_ f
        intro p hp
        obtain ⟨hp,hp'⟩ := List.mem_filter.mp hp
        exact hc a List.mem_cons_self ha p (List.mem_cons_of_mem a hp) (by simpa using hp')
      rw [he] at step
      simpa [List.filter_cons, ha, run_cons] using step

/-- The retained letters can run first, with order preserved in both lists. -/
lemma commute {μ : Measure Mark} [IsProbabilityMeasure μ] {z : ZMod L}
    {b w : List (Letter L)} (ha : Admissible L μ)
    (hi : ∀ g, 0 < μ.real {g} → isolatedFrom fast slow P g)
    (hb : ∀ a ∈ b, 0 < μ.real {a.2}) (hw : w = fast ∨ w = slow)
    (he : b.filter (inRegion P z) = w.map (fun a => (a.1+z,a.2))) (f : Surface L) :
    run b f = run (b.filter (inRegion P z)) (run (b.filter (fun a => !(inRegion P z a))) f) := by
  have fits : Fits b := fun a h => ha.2 a.2 fun hz =>
    (hb a h).ne' ((measureReal_eq_zero_iff (measure_ne_top μ _)).mpr hz)
  refine partition (inRegion P z) b ?_ f
  intro p hp hr q hq hq' v
  refine swap (fits p hp) (fits q hq) ?_ v
  have hm : p ∈ b.filter (inRegion P z) := List.mem_filter.mpr ⟨hp,hr⟩
  rw [he] at hm
  obtain ⟨a,ha',rfl⟩ := List.mem_map.mp hm
  have hm' : a ∈ fast ++ slow := by
    rcases hw with rfl | rfl
    · exact List.mem_append_left _ ha'
    · exact List.mem_append_right _ ha'
  have hout : q.1-z ∉ P := by simpa [inRegion] using hq'
  rintro x ⟨j,hj,ej⟩ ⟨k,hk,ek⟩
  refine hi q.2 (hb q hq) (q.1-z) hout a hm' (x-z) ⟨j,hj,?_⟩ ⟨k,hk,?_⟩
  · apply eq_sub_iff_add_eq.mpr
    rw [add_right_comm]
    exact ej
  · change q.1-z+(k : ZMod L) = x-z
    rw [← add_sub_right_comm, ek]

end TetrominoDeposition.FiniteRing.Test
