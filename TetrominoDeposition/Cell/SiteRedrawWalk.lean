/-
Le Chen. Site redraw proof, the replay of one path on words: a path that meets a redrawn
letter stops at its site and goes on from there in the new word. Book, Chapter 15. No time
appears here, so the box may lie above the observation or contain it.
-/
module

public import TetrominoDeposition.Cell.ReplayWords

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

/-- A path read from its output x down to its input k through a word whose latest
letter comes first. A letter at the current site is a stay, which earns one, or, if
its bit allows it, a move to a neighbour. -/
inductive Walk : List Letter → ℤ → ℤ → ℤ → Prop
  | nil (x : ℤ) : Walk [] x x 0
  | skip {W : List Letter} {z : Letter} {x k q : ℤ} (h : x ≠ z.1) (w : Walk W x k q) :
      Walk (z :: W) x k q
  | stay {W : List Letter} {z : Letter} {x k q : ℤ} (h : x = z.1) (w : Walk W x k q) :
      Walk (z :: W) x k (q+1)
  | move {W : List Letter} {z : Letter} {x x' k q : ℤ} (h : x = z.1) (hz : z.2 = true)
      (hx : x' = x-1 ∨ x' = x+1) (w : Walk W x' k q) : Walk (z :: W) x k q

variable {U V : List Letter} {W W' : List (Letter × Bool)} {f : Profile ℝ} {x i k q p : ℤ}

/-- A path earns at most the height. -/
lemma Walk.le_fold (h : Walk U x k q) (f : Profile ℝ) : (q:ℝ) + f k ≤ U.foldr readRow f x := by
  induction h with
  | nil x => simp
  | @skip W z x k q hz w ih => exact ih.trans (readRow_le z _ x)
  | @stay W z x k q hz w ih =>
    rw [List.foldr_cons]
    have e : W.foldr readRow f x + 1 ≤ readRow z (W.foldr readRow f) x := by
      simp only [readRow, hz, ite_true]
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    push_cast
    linarith
  | @move W z x x' k q hz hb hx w ih =>
    rw [List.foldr_cons]
    refine ih.trans ?_
    simp only [readRow, hz, hb, ite_true]
    rcases hx with rfl | rfl
    · rw [hz]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [hz]; exact (le_max_right _ _).trans (le_max_right _ _)

/-- Some path earns the height. -/
lemma exists_walk (U : List Letter) (f : Profile ℝ) (x : ℤ) :
    ∃ k q : ℤ, Walk U x k q ∧ U.foldr readRow f x = (q:ℝ) + f k := by
  induction U generalizing x with
  | nil => exact ⟨x,0,.nil x,by simp⟩
  | cons z U ih =>
    by_cases hz : x = z.1
    · have st : ∃ k q : ℤ, Walk (z :: U) x k q ∧ U.foldr readRow f x + 1 = (q:ℝ) + f k := by
        obtain ⟨k,q,w,e⟩ := ih x
        exact ⟨k,q+1,.stay hz w,by rw [e]; push_cast; ring⟩
      rw [List.foldr_cons]
      by_cases hb : z.2 = true
      · have e : readRow z (U.foldr readRow f) x = max (U.foldr readRow f x + 1)
            (max (U.foldr readRow f (x-1)) (U.foldr readRow f (x+1))) := by
          simp only [readRow, hz, hb, ite_true]
        rw [e]
        rcases max_choice (U.foldr readRow f x + 1)
          (max (U.foldr readRow f (x-1)) (U.foldr readRow f (x+1))) with h | h
        · rw [h]; exact st
        · rw [h]
          rcases max_choice (U.foldr readRow f (x-1)) (U.foldr readRow f (x+1)) with h | h
          · obtain ⟨k,q,w,e⟩ := ih (x-1)
            exact ⟨k,q,.move hz hb (.inl rfl) w,by rw [h, e]⟩
          · obtain ⟨k,q,w,e⟩ := ih (x+1)
            exact ⟨k,q,.move hz hb (.inr rfl) w,by rw [h, e]⟩
      · have e : readRow z (U.foldr readRow f) x = U.foldr readRow f x + 1 := by
          simp only [readRow, hz, hb, ite_true]
          simp
        rw [e]; exact st
    · obtain ⟨k,q,w,e⟩ := ih x
      refine ⟨k,q,.skip hz w,?_⟩
      rw [List.foldr_cons, ← e]
      simp only [readRow, hz, ite_false]

lemma Walk.append (h : Walk U x i q) (h' : Walk V i k p) : Walk (U ++ V) x k (q+p) := by
  induction h with
  | nil x => simpa using h'
  | skip hz w ih => exact .skip hz (ih h')
  | @stay W z x k q hz w ih =>
    have e : q + 1 + p = q + p + 1 := by ring
    rw [e]; exact .stay hz (ih h')
  | move hz hb hx w ih => exact .move hz hb hx (ih h')

/-- More letters do not hurt: at a new letter the path stays. -/
lemma Walk.insert (h : Walk (keptOf W) x k q) : ∃ q', q ≤ q' ∧ Walk (allOf W) x k q' := by
  induction W generalizing x q with
  | nil => exact ⟨q,le_rfl,h⟩
  | cons z W ih =>
    obtain ⟨z,e⟩ := z
    have e₁ : allOf ((z,e) :: W) = z :: allOf W := rfl
    rw [e₁]
    cases e with
    | false =>
      have e₂ : keptOf ((z,false) :: W) = z :: keptOf W := rfl
      rw [e₂] at h
      cases h with
      | skip hz w => obtain ⟨q',hq,w'⟩ := ih w; exact ⟨q',hq,.skip hz w'⟩
      | stay hz w => obtain ⟨q',hq,w'⟩ := ih w; exact ⟨q'+1,by omega,.stay hz w'⟩
      | move hz hb hx w => obtain ⟨q',hq,w'⟩ := ih w; exact ⟨q',hq,.move hz hb hx w'⟩
    | true =>
      have e₂ : keptOf ((z,true) :: W) = keptOf W := rfl
      rw [e₂] at h
      obtain ⟨q',hq,w'⟩ := ih h
      by_cases hz : x = z.1
      · exact ⟨q'+1,by omega,.stay hz w'⟩
      · exact ⟨q',hq,.skip hz w'⟩

/-- A path avoids the marked letters, or it is cut at the first marked letter it meets. -/
lemma Walk.first_marked (h : Walk (allOf W) x k q) :
    Walk (keptOf W) x k q ∨ ∃ (W₁ : List (Letter × Bool)) (z : Letter) (W₂ : List (Letter × Bool))
      (q₁ q₂ : ℤ), W = W₁ ++ (z,true) :: W₂ ∧ q = q₁ + q₂ ∧ Walk (keptOf W₁) x z.1 q₁ ∧
        Walk (allOf ((z,true) :: W₂)) z.1 k q₂ := by
  induction W generalizing x q with
  | nil => exact .inl h
  | cons z W ih =>
    obtain ⟨z,e⟩ := z
    have e₁ : allOf ((z,e) :: W) = z :: allOf W := rfl
    cases e with
    | true =>
      by_cases hz : x = z.1
      · subst hz
        exact .inr ⟨[],z,W,0,q,rfl,by ring,.nil _,h⟩
      · rw [e₁] at h
        cases h with
        | skip _ w =>
          rcases ih w with w' | ⟨W₁,z',W₂,q₁,q₂,rfl,hq,w₁,w₂⟩
          · exact .inl w'
          · exact .inr ⟨(z,true) :: W₁,z',W₂,q₁,q₂,rfl,hq,w₁,w₂⟩
        | stay hz' _ => exact absurd hz' hz
        | move hz' _ _ _ => exact absurd hz' hz
    | false =>
      rw [e₁] at h
      cases h with
      | skip hz w =>
        rcases ih w with w' | ⟨W₁,z',W₂,q₁,q₂,rfl,hq,w₁,w₂⟩
        · exact .inl (.skip hz w')
        · exact .inr ⟨(z,false) :: W₁,z',W₂,q₁,q₂,rfl,hq,.skip hz w₁,w₂⟩
      | stay hz w =>
        rcases ih w with w' | ⟨W₁,z',W₂,q₁,q₂,rfl,hq,w₁,w₂⟩
        · exact .inl (.stay hz w')
        · exact .inr ⟨(z,false) :: W₁,z',W₂,q₁+1,q₂,rfl,by omega,.stay hz w₁,w₂⟩
      | move hz hb hx w =>
        rcases ih w with w' | ⟨W₁,z',W₂,q₁,q₂,rfl,hq,w₁,w₂⟩
        · exact .inl (.move hz hb hx w')
        · exact .inr ⟨(z,false) :: W₁,z',W₂,q₁,q₂,rfl,hq,.move hz hb hx w₁,w₂⟩

lemma keptOf_append (W₁ W₂ : List (Letter × Bool)) :
    keptOf (W₁ ++ W₂) = keptOf W₁ ++ keptOf W₂ := by
  simp only [keptOf, List.filter_append, List.map_append]

lemma allOf_append (W₁ W₂ : List (Letter × Bool)) :
    allOf (W₁ ++ W₂) = allOf W₁ ++ allOf W₂ := by
  simp only [allOf, List.map_append]

/-- A cut of the unmarked letters comes from a cut of the word. -/
lemma keptOf_split (h : keptOf W = U ++ V) :
    ∃ W₁ W₂, W = W₁ ++ W₂ ∧ keptOf W₁ = U ∧ keptOf W₂ = V := by
  obtain ⟨A,B,e,hA,hB⟩ := List.map_eq_append_iff.1 h
  obtain ⟨W₁,W₂,rfl,h₁,h₂⟩ := List.filter_eq_append_iff.1 e
  exact ⟨W₁,W₂,rfl,by rw [keptOf, h₁, hA],by rw [keptOf, h₂, hB]⟩

/-- The replay of one path. T and T' are the old and the new word above the
observation, with the same unmarked letters, and f and g are the old and the new
remaining heights there. Either the path reaches its site i in the new word and
earns no less, or it is cut at a site j of S. Then a path of the new word goes
through j to a site k, and it earns, with the remaining height at k, the old total
less the old height at j at the cut and plus the new one. The old path runs from j
to i and the new one from j to k. -/
theorem site_replay (S : Set ℤ) {T T' : List (Letter × Bool)}
    (hS : ∀ z ∈ T, z.2 = true → z.1.1 ∈ S) (hk : keptOf T = keptOf T') (f g : Profile ℝ)
    (h : Walk (allOf T) x i q) :
    (∃ q', q ≤ q' ∧ Walk (allOf T') x i q') ∨
      ∃ j ∈ S, ∃ (T₁ T₂ T₁' T₂' : List (Letter × Bool)) (k p p' q' : ℤ),
        T = T₁ ++ T₂ ∧ T' = T₁' ++ T₂' ∧ Walk (allOf T₂) j i p ∧ Walk (allOf T₂') j k p' ∧
        Walk (allOf T') x k q' ∧
        (q:ℝ) + f i - (allOf T₂).foldr readRow f j + (allOf T₂').foldr readRow g j ≤
          (q':ℝ) + g k := by
  rcases h.first_marked with w | ⟨T₁,z,T₂,q₁,q₂,rfl,hq,w₁,w₂⟩
  · rw [hk] at w
    exact .inl w.insert
  · have hz : z.1 ∈ S := hS (z,true) (by simp) rfl
    rw [keptOf_append] at hk
    obtain ⟨T₁',T₂',rfl,e₁,-⟩ := keptOf_split hk.symm
    rw [← e₁] at w₁
    obtain ⟨r,hr,w₁'⟩ := w₁.insert
    obtain ⟨k,p',w₂',e⟩ := exists_walk (allOf T₂') g z.1
    refine .inr ⟨z.1,hz,T₁,_,T₁',T₂',k,q₂,p',r+p',rfl,rfl,w₂,w₂',?_,?_⟩
    · rw [allOf_append]; exact w₁'.append w₂'
    · have b := w₂.le_fold f
      have hr' : (q₁:ℝ) ≤ r := by exact_mod_cast hr
      rw [e, hq]
      push_cast
      linarith

end Competition

end TetrominoDeposition.Cell
