/-
Le Chen. T:sh-order, I13e–g. D3. The actual points of a sequential run. These are finite
even if one or more steps encounter a collision. Book, Chapter 20. Adapts
Sh.AnchorCrossings.ComposeSteps.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.ComposeRun

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Function
open scoped Classical

namespace TetrominoDeposition.Sh.Upright.Crossing.Compose

open Shells
open Cell (Tag)
open Shells.Diameter (Region)
open Shells.Lines (Clock Change Adds Agree)

variable {I V : Type} {Q : Region} {R : I → Region} {U : I → Clock → V → Points}
  {f : I → Clock → V → Clock} {s : List I} {X Y Z : Clock} {x : I → V}

def extra (X Y : Clock) : Points :=
  {u | Launch Y.1 u.1 u.2 ∧ ¬ Launch X.1 u.1 u.2}

lemma extra_eq {N : Points} (h : Adds N X Y) : extra X Y = N := by
  ext u
  exact ⟨fun a => ((h.2 _ _).mp a.1).resolve_left a.2,
    fun hu => ⟨(h.2 _ _).mpr (.inr hu),h.1 u hu u.2⟩⟩

lemma compose_adds {M N : Points} (h : Adds M X Y) (h' : Adds N Y Z) :
    Adds (M ∪ N) X Z := by
  refine ⟨?_,fun t z => ?_⟩
  · rintro p (hp|hp) z hz
    · exact h.1 _ hp z hz
    · exact h'.1 _ hp z ((h.2 _ _).mpr (.inl hz))
  · rw [h'.2,h.2,or_assoc,mem_union]

lemma add_agree {D : Region} {X' Y' : Clock} {M : Points} (h : Agree D X.1 Y.1)
    (hx : Adds M X X') (hy : Adds M Y Y') : Agree D X'.1 Y'.1 :=
  fun t ht z hz => by rw [hx.2,hy.2,h t ht z hz]

variable [MeasurableSpace V] {D : Region} {P : Clock → V → Points}
  {g : Clock → V → Clock} {v : V}

lemma step_cases (h : Change D P g) (X : Clock) (v : V) :
    Adds (P X v) X (g X v) ∨ g X v = X := by
  by_cases he : ∃ u ∈ P X v, ∃ z, Launch X.1 u.1 z
  · exact .inr (h.stays X v he)
  · exact .inl (h.adds X v fun u hu z hz => he ⟨u,hu,z,hz⟩)

lemma step_adds (h : Change D P g) (X : Clock) (v : V) :
    Adds (extra X (g X v)) X (g X v) := by
  rcases step_cases h X v with ha|he
  · rwa [extra_eq ha]
  · rw [he]
    exact ⟨fun _ hu => (hu.2 hu.1).elim,fun _ _ => (or_iff_left fun h => h.2 h.1).symm⟩

lemma step_sub (h : Change D P g) (X : Clock) (v : V) : extra X (g X v) ⊆ P X v := by
  rcases step_cases h X v with ha|he
  · rw [extra_eq ha]
  · rw [he]
    exact fun u hu => False.elim (hu.2 hu.1)

lemma step_compare (h : Change D P g) (he : P X v = P Y v)
    (hf : Adds (P X v) X (g X v) ∨
      ∀ p ∈ extra Y (g Y v), ∀ z, ¬ Launch X.1 p.1 z) :
    extra Y (g Y v) ⊆ extra X (g X v) := by
  intro p hp
  have ha : Adds (P X v) X (g X v) := by
    rcases hf with ha|hf
    · exact ha
    rcases step_cases h Y v with hy|hy
    · rw [extra_eq hy,← he] at hf
      exact h.adds X v hf
    · rw [hy] at hp
      exact (hp.2 hp.1).elim
  rw [extra_eq ha,he]
  exact step_sub h _ _ hp

lemma step_local (h : Change D P g)
    (hD : Q.lo ≤ D.lo ∧ D.hi ≤ Q.hi ∧ D.sites ⊆ Q.sites)
    (hxy : Agree (Region.mk Q.lo Q.hi univ) X.1 Y.1) (v : V) :
    extra X (g X v) = extra Y (g Y v) := by
  have he : P X v = P Y v := h.reads X Y
    (fun t ht z _ => hxy t ⟨hD.1.trans ht.1, ht.2.trans hD.2.1⟩ z trivial) v
  have ht (W : Clock) (p) (hp : p ∈ extra W (g W v)) : p.1 ∈ Icc Q.lo Q.hi := by
    obtain ⟨h₁,h₂⟩ := ((h.inside _ _).2 _ (step_sub h _ _ hp)).1
    exact ⟨hD.1.trans h₁.le,h₂.le.trans hD.2.1⟩
  exact Set.Subset.antisymm
    (step_compare h he.symm (.inr fun p hp z hz =>
      (step_adds h _ _).1 p hp z ((hxy _ (ht X p hp) z trivial).mpr hz)))
    (step_compare h he (.inr fun p hp z hz =>
      (step_adds h _ _).1 p hp z ((hxy _ (ht Y p hp) z trivial).mp hz)))

lemma step_agree (h : Change D P g)
    (hD : Q.lo ≤ D.lo ∧ D.hi ≤ Q.hi ∧ D.sites ⊆ Q.sites)
    (hxy : Agree (Region.mk Q.lo Q.hi univ) X.1 Y.1) (v : V) :
    Agree (Region.mk Q.lo Q.hi univ) (g X v).1 (g Y v).1 := by
  have hx := step_adds h X v
  rw [step_local h hD hxy v] at hx
  exact add_agree hxy hx (step_adds h _ _)

lemma run_local (hc : ∀ i, Change (R i) (U i) (f i))
    (hQ : ∀ i, Q.lo ≤ (R i).lo ∧ (R i).hi ≤ Q.hi ∧ (R i).sites ⊆ Q.sites)
    (s : List I) (hxy : Agree (Region.mk Q.lo Q.hi univ) X.1 Y.1) (x : I → V) :
    Agree (Region.mk Q.lo Q.hi univ) (run f s X x).1 (run f s Y x).1 := by
  induction s generalizing X Y with
  | nil => exact hxy
  | cons i l ih => exact ih (step_agree (hc i) (hQ i) hxy (x i))

lemma pass_local (hc : ∀ i, Change (R i) (U i) (f i))
    (hQ : ∀ i, Q.lo ≤ (R i).lo ∧ (R i).hi ≤ Q.hi ∧ (R i).sites ⊆ Q.sites)
    (s : List I) (hxy : Agree (Region.mk Q.lo Q.hi univ) X.1 Y.1) (x : I → V) :
    Pass f s X x ↔ Pass f s Y x := by
  suffices H : ∀ A B : Clock, Agree (Region.mk Q.lo Q.hi univ) A.1 B.1 →
      (exams f s X A x ↔ exams f s Y B x) from H X Y hxy
  induction s with
  | nil => intro A B _; simp [exams]
  | cons i l ih =>
    intro A B hab
    have e := step_local (hc i) (hQ i) hab (x i)
    have hA := step_adds (hc i) A (x i)
    have hB := step_adds (hc i) B (x i)
    have he := step_agree (hc i) (hQ i) hab (x i)
    rw [exams,exams,ih _ _ he,empty_iff (step_adds (hc i) X _),
      empty_iff (step_adds (hc i) Y _),step_local (hc i) (hQ i) hxy]
    simp only [ne_eq,empty_iff hA,empty_iff hB,e]

def actual (f : I → Clock → V → Clock) (s : List I) (X : Clock) (x : I → V) :=
  extra X (run f s X x)

lemma actual_adds (hc : ∀ i, Change (R i) (U i) (f i)) (s : List I) (X : Clock) (x : I → V) :
    Adds (actual f s X x) X (run f s X x) := by
  induction s generalizing X with
  | nil => exact ⟨fun _ hu => (hu.2 hu.1).elim,fun _ _ => (or_iff_left fun h => h.2 h.1).symm⟩
  | cons i l ih =>
    have ha := compose_adds (step_adds (hc i) X (x i)) (ih (f i X (x i)))
    rw [show actual f (i :: l) X x = _ from extra_eq ha]
    exact ha

lemma actual_cons (hc : ∀ i, Change (R i) (U i) (f i)) (i : I)
    (s : List I) (X : Clock) (x : I → V) :
    actual f (i :: s) X x = extra X (f i X (x i)) ∪ actual f s (f i X (x i)) x :=
  extra_eq (compose_adds (step_adds (hc i) X (x i))
    (actual_adds hc s (f i X (x i)) x))

lemma actual_finite (hc : ∀ i, Change (R i) (U i) (f i)) (s : List I) (X : Clock) (x : I → V) :
    (actual f s X x).Finite := by
  induction s generalizing X with
  | nil => simp [actual,extra,run]
  | cons i s ih =>
    rw [actual_cons hc]
    exact (((hc i).inside X (x i)).1.subset (step_sub (hc i) _ _)).union (ih _)

lemma actual_source (hc : ∀ i, Change (R i) (U i) (f i)) {u : ℝ × Tag}
    (hu : u ∈ actual f s X x) : ∃ i W, u ∈ U i W (x i) := by
  induction s generalizing X with
  | nil => exact (hu.2 hu.1).elim
  | cons i s ih =>
    rw [actual_cons hc] at hu
    exact hu.elim (fun h => ⟨i,X,step_sub (hc i) _ _ h⟩) (fun h => ih h)

lemma actual_inside (hc : ∀ i, Change (R i) (U i) (f i))
    (hQ : ∀ i, Q.lo ≤ (R i).lo ∧ (R i).hi ≤ Q.hi ∧ (R i).sites ⊆ Q.sites)
    {u : ℝ × Tag} (hu : u ∈ actual f s X x) :
    u.1 ∈ Ioo Q.lo Q.hi ∧ u.2.1 ∈ Q.sites := by
  obtain ⟨i,W,hi⟩ := actual_source hc hu
  obtain ⟨⟨h₁,h₂⟩,hz⟩ := ((hc i).inside _ _).2 _ hi
  exact ⟨⟨(hQ i).1.trans_lt h₁,h₂.trans_le (hQ i).2.1⟩,(hQ i).2.2 hz⟩

lemma actual_local (hc : ∀ i, Change (R i) (U i) (f i))
    (hQ : ∀ i, Q.lo ≤ (R i).lo ∧ (R i).hi ≤ Q.hi ∧ (R i).sites ⊆ Q.sites)
    (s : List I) (hxy : Agree (Region.mk Q.lo Q.hi univ) X.1 Y.1) (x : I → V) :
    actual f s X x = actual f s Y x := by
  induction s generalizing X Y with
  | nil => simp [actual,extra,run]
  | cons i l ih =>
    have e := step_local (hc i) (hQ i) hxy (x i)
    have he := step_agree (hc i) (hQ i) hxy (x i)
    rw [actual_cons hc,actual_cons hc,e,ih he]

end TetrominoDeposition.Sh.Upright.Crossing.Compose
