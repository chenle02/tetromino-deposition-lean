/- Le Chen. T:line-variance. Invariant choice before locating the slice. Book, Chapter 13. -/
module

public import TetrominoDeposition.LineVariance.SelectedGain.ChoiceTarget

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace TetrominoDeposition.LineVariance.SelectedGain

open Graphical EveryJar

private theorem kept (hl : LocalLetters) {X Y : List JarLetter} (h : reorder X Y)
    (s : JarState) (a : ℤ) :
    X.foldl back s = Y.foldl back s ∧ rankAt a X = rankAt a Y := by
  induction h with
  | refl => exact ⟨rfl,rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ i j => exact ⟨i.1.trans j.1, i.2.trans j.2⟩
  | rel _ _ e =>
    obtain ⟨U,V,z,w,far,rfl,rfl⟩ := e
    constructor
    · simp only [List.foldl_append, List.foldl_cons, (hl.backward_swap z w far _).1]
    · exact (((List.Perm.swap w z V).append_left U).filter (fun v => v.1 == a)).length_eq

private abbrev raw (X : List JarLetter) := X.map ordinary
private abbrev inserted (P Q : List JarLetter) (E : List Mark) :=
  raw P ++ E.map (fun g => ((none,g) : JarLaunch)) ++ raw Q

private theorem drop_raw (X : List JarLetter) : jarOrdinary (raw X) = X := by
  induction X with
  | nil => rfl
  | cons z X ih => exact congrArg (z :: ·) ih

private theorem projections (f : ℤ → Bool) (L R : List JarLetter) (E : List Mark) :
    marked f (inserted L R E) = inserted (inside f L) (inside f R) E ∧
    jarOrdinary (inserted L R E) = L ++ R := by
  have take (X : List JarLetter) : marked f (raw X) = raw (inside f X) := by
    induction X with
    | nil => rfl
    | cons z X ih =>
      cases hz : f z.1 <;> simp [marked, raw, inside, ordinary, hz] at ih ⊢ <;> exact ih
  let Z := E.map (fun g => ((none,g) : JarLaunch))
  have he : marked f Z = Z ∧ jarOrdinary Z = [] := by
    unfold Z
    induction E with
    | nil => exact ⟨rfl,rfl⟩
    | cons g E ih => exact ⟨congrArg ((none,g) :: ·) ih.1,ih.2⟩
  have m (X Y : List JarLaunch) : marked f (X ++ Y) = marked f X ++ marked f Y :=
    List.filter_append X Y
  have o (X Y : List JarLaunch) : jarOrdinary (X ++ Y) = jarOrdinary X ++ jarOrdinary Y :=
    List.filterMap_append
  unfold Z at he
  simp only [inserted, m, o, take, drop_raw, he.1, he.2, List.append_nil, and_self]

-- Sorting the ordinary prefix leaves all foreign letters at the end.
-- The cut can be tested either before or after that final block.
private theorem near_inside (hl : LocalLetters) (ht : WordTransfer)
    (s : JarState) (f : ℤ → Bool) (L : List JarLetter) (a : ℤ)
    (hs : separated f L) (far : ∀ z ∈ outside f L, 20 < |z.1 - a|) :
    nearCut a (L.foldl back s).2 ↔ nearCut a ((inside f L).foldl back s).2 := by
  rw [(kept hl (ht.partition f L hs) s a).1, List.foldl_append]
  let r := (inside f L).foldl back s
  have eq := fun h => (hl.gap a r (outside f L) far h (outside f L) []
    (List.append_nil _).symm).1
  constructor
  · intro h
    exact (eq (Or.inr h)) ▸ h
  · intro h
    rw [eq (Or.inl h)]
    exact h

private def works (d p : ℤ) (o : Occurrence) (P Q : List JarLetter) : Prop :=
  nearCut o.z.1 (P.foldl back (jarStart d p, 0)).2 ∧
    ∀ e : Mark, improves d p (inserted P Q (if o.wait then [e,o.z.2] else [o.z.2]))

-- Apply C11c to a window containing the chosen letter. The two uses
-- below have a one-letter or two-letter window.
private theorem move (hl : LocalLetters) (ht : WordTransfer)
    (d p : ℤ) (o : Occurrence) (f : ℤ → Bool) (U L R W U' L' R' W' : List JarLetter)
    (hu : reorder U U') (hw : reorder W W')
    (hi : inside f L = inside f L') (hj : inside f R = inside f R')
    (hv : outside f (L ++ R) = outside f (L' ++ R'))
    (hs : separated f (L ++ R)) (hs' : separated f (L' ++ R'))
    (hz : o.z ∈ inside f (L ++ R)) (h : works d p o (U ++ L) (R ++ W)) :
    works d p o (U' ++ L') (R' ++ W') := by
  have test (A B : List JarLetter) (s : JarState) (k : separated f (A ++ B))
      (m : o.z ∈ inside f (A ++ B)) : nearCut o.z.1 (A.foldl back s).2 ↔
        nearCut o.z.1 ((inside f A).foldl back s).2 := by
    apply near_inside hl ht s f A o.z.1
    · exact fun x hx y hy => k x (List.mem_append_left _ hx) y (List.mem_append_left _ hy)
    · intro z hZ
      rw [abs_sub_comm]
      obtain ⟨mz,ez⟩ := List.mem_filter.mp hZ
      exact k _ (List.mem_filter.mp m).1 z (List.mem_append_left _ mz)
        (List.mem_filter.mp m).2 (by simpa using ez)
  constructor
  · have hk := h.1
    have hz' : o.z ∈ inside f (L' ++ R') := by
      have ap (X Y) : inside f (X ++ Y) = inside f X ++ inside f Y := List.filter_append _ _
      rwa [ap, ← hi, ← hj, ← ap]
    rw [List.foldl_append, test L R _ hs hz, hi, (kept hl hu _ o.z.1).1] at hk
    rw [List.foldl_append, test L' R' _ hs' hz']
    exact hk
  · intro e
    let E := if o.wait then [e,o.z.2] else [o.z.2]
    have proj := projections f L' R' E
    have pass := ht.transfer d p o.z.1 f U L R W E (raw U') (inserted L' R' E) (raw W')
      ⟨o.z.2,hz⟩ hs h.1 (h.2 e) (by rw [drop_raw]; exact hu) (by rw [drop_raw]; exact hw)
      (by rw [proj.2,hv]; exact .refl _) (by rw [hi,hj]; exact proj.1)
    change improves d p (inserted (U' ++ L') (R' ++ W') E)
    simpa only [inserted, raw, List.map_append, List.append_assoc] using pass

private def goodSplit (d p : ℤ) (o : Occurrence) (U V : List JarLetter) : Prop :=
  rankAt o.z.1 U = o.rank ∧ works d p o (if o.wait then U ++ [o.z] else U)
    (if o.wait then V else o.z :: V)

-- The moving window consists of the occurrence and a list of letters
-- distant from it. Keep the order of that list and change its split.
private theorem shift_split (hl : LocalLetters) (ht : WordTransfer)
    (d p : ℤ) (o : Occurrence) (U A B W U' A' B' W' : List JarLetter)
    (hu : reorder U U') (hw : reorder W W') (he : A ++ B = A' ++ B')
    (far : ∀ w ∈ A ++ B, 20 < |o.z.1 - w.1|)
    (h : goodSplit d p o (U ++ A) (B ++ W)) :
    goodSplit d p o (U' ++ A') (B' ++ W') := by
  let f := fun i : ℤ => i == o.z.1
  have ff : f o.z.1 = true := by simp [f]
  have parts (X : List JarLetter) (hx : ∀ w ∈ X, w ∈ A ++ B) :
      inside f X = [] ∧ outside f X = X := by
    have none (w : JarLetter) (m : w ∈ X) : f w.1 = false := by
      have ne : w.1 ≠ o.z.1 := by
        intro e
        have := far w (hx w m)
        simp [e] at this
      simp [f,ne]
    exact ⟨List.filter_eq_nil_iff.mpr fun w m => by simp [none w m],
      List.filter_eq_self.mpr fun w m => by simp [none w m]⟩
  have sep (P Q : List JarLetter) (e : A ++ B = P ++ Q) :
      separated f (P ++ o.z :: Q) := by
    intro z hz w hw' ez ew
    have eq : z.1 = o.z.1 := by simpa [f] using ez
    rw [eq]
    apply far
    rw [e]
    have ne : w ≠ o.z := by rintro rfl; simp [f] at ew
    simpa [ne] using hw'
  have ap (X Y) : inside f (X ++ Y) = inside f X ++ inside f Y := List.filter_append _ _
  have ao (X Y) : outside f (X ++ Y) = outside f X ++ outside f Y := List.filter_append _ _
  have l := parts A (fun _ k => List.mem_append_left _ k)
  have r := parts B (fun _ k => List.mem_append_right _ k)
  have l' := parts A' (fun _ k => by rw [he]; exact List.mem_append_left _ k)
  have r' := parts B' (fun _ k => by rw [he]; exact List.mem_append_right _ k)
  have i (X) : inside f (o.z :: X) = o.z :: inside f X := by simp [inside,ff]
  have j (X) : outside f (o.z :: X) = outside f X := by simp [outside,ff]
  have v : outside f (A ++ o.z :: B) = outside f (A' ++ o.z :: B') := by
    rw [ao,ao,j,j,l.2,l'.2,r.2,r'.2,he]
  have mem : o.z ∈ inside f (A ++ o.z :: B) := by simp [inside,ff]
  have k := h.2
  constructor
  · have t := (kept hl hu (jarStart d p,0) o.z.1).2
    have rank (X Y) : rankAt o.z.1 (X ++ Y) = rankAt o.z.1 X + (inside f Y).length := by
      simp [rankAt,inside,f]
    rw [rank,l'.1,← t]
    have eq := h.1
    rwa [rank,l.1] at eq
  · cases b : o.wait with
    | false =>
      simp only [b, Bool.false_eq_true, ↓reduceIte] at k
      exact move hl ht d p o f U A (o.z :: B) W U' A' (o.z :: B') W' hu hw
        (l.1.trans l'.1.symm) (by rw [i,i,r.1,r'.1]) v (sep _ _ rfl) (sep _ _ he) mem k
    | true =>
      simp only [b, ↓reduceIte, List.append_assoc] at k ⊢
      exact move hl ht d p o f U (A ++ [o.z]) B W U' (A' ++ [o.z]) B' W' hu hw
        (by rw [ap,ap,l.1,l'.1]) (r.1.trans r'.1.symm)
        (by simpa only [List.append_assoc,List.singleton_append] using v)
        (by simpa only [List.append_assoc,List.singleton_append] using sep A B rfl)
        (by simpa only [List.append_assoc,List.singleton_append] using sep A' B' he)
        (by simpa only [List.append_assoc,List.singleton_append] using mem) k

private theorem outer_split (hl : LocalLetters) (ht : WordTransfer)
    (d p : ℤ) (o : Occurrence) {U V U' V' : List JarLetter}
    (hu : reorder U U') (hv : reorder V V') (h : goodSplit d p o U V) :
    goodSplit d p o U' V' := by
  simpa using shift_split hl ht d p o U [] [] V U' [] [] V' hu hv rfl
    (by simp) (by simpa using h)

-- Locate the occurrence before, within, or after the exchanged pair.
-- The two inside cases use the same split lemma in opposite directions.
private theorem single_step (hl : LocalLetters) (ht : WordTransfer)
    (d p : ℤ) (R : ℝ) (o : Occurrence) {X Y : List JarLetter}
    (e : exchange X Y) (h : usable d p R X o) : usable d p R Y o := by
  obtain ⟨P,Q,x,y,far,rfl,rfl⟩ := e
  obtain ⟨bound,sticky,U,V,eq,rest⟩ := h
  have hs : goodSplit d p o U V := rest
  refine ⟨bound, sticky, ?_⟩
  change ∃ A B, P ++ y :: x :: Q = A ++ o.z :: B ∧ goodSplit d p o A B
  have first (he : P = U) (ex : x = o.z) (ev : V = y :: Q) :
      ∃ A B, P ++ y :: x :: Q = A ++ o.z :: B ∧ goodSplit d p o A B := by
    subst P x V
    refine ⟨U ++ [y], Q, by simp, ?_⟩
    exact shift_split hl ht d p o U [] [y] Q U [y] [] Q (.refl _) (.refl _) rfl
      (by simpa using far) (by simpa using hs)
  rcases List.append_eq_append_iff.mp eq with ⟨T,hT,he⟩ | ⟨T,hT,he⟩
  · cases T with
    | nil =>
      simp only [List.append_nil] at hT
      obtain ⟨ex,ev⟩ := List.cons.inj he
      exact first hT.symm ex ev.symm
    | cons t T =>
      rw [List.cons_append] at he
      obtain ⟨ex,ev⟩ := List.cons.inj he
      subst U t
      cases T with
      | nil =>
        obtain ⟨ey,eqv⟩ := List.cons.inj ev
        subst y Q
        refine ⟨P, x :: V, by simp, ?_⟩
        have rev : 20 < |o.z.1 - x.1| := by rw [abs_sub_comm]; exact far
        simpa using shift_split hl ht d p o P [x] [] V P [] [x] V (.refl _) (.refl _) rfl
          (by simpa using rev) hs
      | cons w T =>
        rw [List.cons_append] at ev
        obtain ⟨ey,et⟩ := List.cons.inj ev
        subst w
        refine ⟨P ++ y :: x :: T, V, ?_, ?_⟩
        · simp [et]
        · exact outer_split hl ht d p o (.rel _ _ ⟨P,T,x,y,far,rfl,rfl⟩) (.refl _) hs

  · cases T with
    | nil =>
      simp only [List.append_nil] at hT
      obtain ⟨ex,ev⟩ := List.cons.inj he
      exact first hT ex.symm ev
    | cons t T =>
      rw [List.cons_append] at he
      obtain ⟨ex,ev⟩ := List.cons.inj he
      subst P V t
      refine ⟨U,T ++ y :: x :: Q, ?_, ?_⟩
      · simp
      · exact outer_split hl ht d p o (.refl _) (.rel _ _ ⟨T,Q,x,y,far,rfl,rfl⟩) hs
-- Choose from the predicate of all usable occurrences, so that the
-- representative of the word never enters the choice function.
public theorem choiceFromTransfer : ChoiceFromTransfer := by
  classical
  intro hl ht d p R
  have invariant {X Y : List JarLetter} (h : reorder X Y) :
      usable d p R X = usable d p R Y := by
    funext o
    apply propext
    induction h with
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i j => exact i.trans j
    | rel _ _ e =>
      refine ⟨single_step hl ht d p R o e, single_step hl ht d p R o ?_⟩
      obtain ⟨U,V,z,w,far,rfl,rfl⟩ := e
      exact ⟨U,V,w,z,by rw [abs_sub_comm]; exact far,rfl,rfl⟩
  let pick (S : Occurrence → Prop) : Option Occurrence :=
    if h : ∃ o, S o then some h.choose else none
  refine ⟨fun X => pick (usable d p R X), fun _ _ e => congrArg pick (invariant e), ?_, ?_⟩
  · intro X o e
    dsimp only [pick] at e
    split at e
    · rename_i hex
      exact Option.some.inj e ▸ hex.choose_spec
    · cases e
  · intro X hex
    exact ⟨hex.choose, dite_eq_left hex⟩

end TetrominoDeposition.LineVariance.SelectedGain
